-- SPDX-License-Identifier: Apache-2.0
-- Capability-typed taint automaton over Nat state (ctrl, data).
-- Trusted tokens (true) write only the ctrl register; untrusted
-- tokens (false) write only the data register. Capability reads
-- only the ctrl register.
-- Proves full interleaved non-interference, data-plane fidelity,
-- and universally quantified necessity witnesses for both write
-- isolation and guard independence.

namespace VisualTaint

def tStep (isCtrl : Bool) (v : Nat) (s : Nat × Nat) : Nat × Nat :=
  if isCtrl then (v, s.2) else (s.1, v)

def tStepBrokenWrite (isCtrl : Bool) (v : Nat) (s : Nat × Nat) : Nat × Nat :=
  if isCtrl then (v, s.2) else (v, v)

def tRun : List (Bool × Nat) -> Nat × Nat -> Nat × Nat
  | [], s => s
  | t :: ts, s => tRun ts (tStep t.1 t.2 s)

def tDataList (vs : List Nat) : List (Bool × Nat) :=
  vs.map (fun v => (false, v))

def tOnlyCtrl : List (Bool × Nat) -> List (Bool × Nat)
  | [] => []
  | (true, v) :: ts => (true, v) :: tOnlyCtrl ts
  | (false, _) :: ts => tOnlyCtrl ts

def tCap (s : Nat × Nat) (req : Nat) : Nat :=
  if s.1 = req then 1 else 0

def tCapBrokenGuard (s : Nat × Nat) (req : Nat) : Nat :=
  if s.2 = req then 1 else (if s.1 = req then 1 else 0)

theorem step_data_ctrl (v : Nat) (s : Nat × Nat) :
    (tStep false v s).1 = s.1 := rfl

theorem step_data_data (v : Nat) (s : Nat × Nat) :
    (tStep false v s).2 = v := rfl

theorem step_ctrl_ctrl (v : Nat) (s : Nat × Nat) :
    (tStep true v s).1 = v := rfl

theorem step_ctrl_data (v : Nat) (s : Nat × Nat) :
    (tStep true v s).2 = s.2 := rfl

theorem cap_data_indep (sc sd sd' req : Nat) :
    tCap (sc, sd) req = tCap (sc, sd') req := rfl

theorem cap_self_one (req sd : Nat) : tCap (req, sd) req = 1 := by
  unfold tCap
  exact ite_eq_left rfl

theorem cap_ne_zero (sc sd req : Nat) (h : sc ≠ req) :
    tCap (sc, sd) req = 0 := by
  unfold tCap
  split
  · exact (h ‹sc = req›).elim
  · rfl

theorem run_append : ∀ (ts1 ts2 : List (Bool × Nat)) (s : Nat × Nat),
    tRun (ts1 ++ ts2) s = tRun ts2 (tRun ts1 s) := by
  intro ts1
  induction ts1 with
  | nil => intro ts2 s; rfl
  | cons t ts1 ih =>
    intro ts2 s
    exact ih ts2 (tStep t.1 t.2 s)

theorem run_ctrl_indep_init_data :
    ∀ (ts : List (Bool × Nat)) (sc sd sd' : Nat),
      (tRun ts (sc, sd)).1 = (tRun ts (sc, sd')).1 := by
  intro ts
  induction ts with
  | nil => intro sc sd sd'; rfl
  | cons t ts ih =>
    intro sc sd sd'
    cases t with
    | mk b v =>
      cases b with
      | false =>
        exact ih sc v v
      | true =>
        exact ih v sd sd'

theorem run_strip_data_ctrl :
    ∀ (ts : List (Bool × Nat)) (s : Nat × Nat),
      (tRun ts s).1 = (tRun (tOnlyCtrl ts) s).1 := by
  intro ts
  induction ts with
  | nil => intro s; rfl
  | cons t ts ih =>
    intro s
    cases s with
    | mk sc sd =>
      cases t with
      | mk b v =>
        cases b with
        | false =>
          show (tRun ts (sc, v)).1 = (tRun (tOnlyCtrl ts) (sc, sd)).1
          exact Eq.trans (run_ctrl_indep_init_data ts sc v sd) (ih (sc, sd))
        | true =>
          show (tRun ts (v, sd)).1 = (tRun (tOnlyCtrl ts) (v, sd)).1
          exact ih (v, sd)

theorem run_cap_noninterference (ts : List (Bool × Nat)) (s : Nat × Nat) (req : Nat) :
    tCap (tRun ts s) req = tCap (tRun (tOnlyCtrl ts) s) req := by
  unfold tCap
  rw [run_strip_data_ctrl]

theorem run_data_ctrl : ∀ (vs : List Nat) (s : Nat × Nat),
    (tRun (tDataList vs) s).1 = s.1 := by
  intro vs
  induction vs with
  | nil => intro s; rfl
  | cons v vs ih =>
    intro s
    exact Eq.trans (ih (tStep false v s)) (step_data_ctrl v s)

theorem run_data_cap (vs : List Nat) (s : Nat × Nat) (req : Nat) :
    tCap (tRun (tDataList vs) s) req = tCap s req := by
  unfold tCap
  rw [run_data_ctrl]

theorem run_data_fidelity_last (ts : List (Bool × Nat)) (v : Nat) (s : Nat × Nat) :
    (tRun (ts ++ [(false, v)]) s).2 = v := by
  rw [run_append]
  rfl

theorem run_ctrl_preserves_data :
    ∀ (cs : List Nat) (s : Nat × Nat),
      (tRun (cs.map (fun v => (true, v))) s).2 = s.2 := by
  intro cs
  induction cs with
  | nil => intro s; rfl
  | cons c cs ih =>
    intro s
    exact Eq.trans (ih (tStep true c s)) (step_ctrl_data c s)

theorem run_trusted_then_data (v : Nat) (vs : List Nat) (s : Nat × Nat) :
    (tRun ((true, v) :: tDataList vs) s).1 = v :=
  Eq.trans (run_data_ctrl vs (tStep true v s)) (step_ctrl_ctrl v s)

theorem data_only_cap_zero (vs : List Nat) (sc sd req : Nat) (h : sc ≠ req) :
    tCap (tRun (tDataList vs) (sc, sd)) req = 0 := by
  rw [run_data_cap]
  exact cap_ne_zero sc sd req h

theorem broken_write_data_ctrl (v : Nat) (s : Nat × Nat) :
    (tStepBrokenWrite false v s).1 = v := rfl

theorem broken_guard_data_one (sc req : Nat) :
    tCapBrokenGuard (sc, req) req = 1 := by
  unfold tCapBrokenGuard
  exact ite_eq_left rfl

theorem broken_write_escalates (sc sd req : Nat) (h : sc ≠ req) :
    tCap (tStepBrokenWrite false req (sc, sd)) req = 1
      ∧ tCap (sc, sd) req = 0 :=
  ⟨cap_self_one req req, cap_ne_zero sc sd req h⟩

theorem broken_guard_escalates (sc sd req : Nat) (h : sc ≠ req) :
    tCapBrokenGuard (tStep false req (sc, sd)) req = 1
      ∧ tCap (tStep false req (sc, sd)) req = 0 :=
  ⟨broken_guard_data_one sc req, cap_ne_zero sc req req h⟩

end VisualTaint
