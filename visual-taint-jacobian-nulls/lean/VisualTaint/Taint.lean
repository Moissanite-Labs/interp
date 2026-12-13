-- SPDX-License-Identifier: Apache-2.0
-- Capability-typed taint automaton over Nat state (ctrl, data).
-- Trusted tokens (true) write only the ctrl register; untrusted
-- tokens (false) write only the data register. Capability reads
-- only the ctrl register.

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

theorem run_nil (s : Nat × Nat) : tRun [] s = s := rfl

theorem run_cons (t : Bool × Nat) (ts : List (Bool × Nat)) (s : Nat × Nat) :
    tRun (t :: ts) s = tRun ts (tStep t.1 t.2 s) := rfl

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

theorem run_data_fidelity (v : Nat) (s : Nat × Nat) :
    (tRun [(false, v)] s).2 = v := rfl

theorem run_two_data (a b : Nat) (s : Nat × Nat) :
    (tRun [(false, a), (false, b)] s).2 = b := rfl

theorem run_trusted_then_data (v : Nat) (vs : List Nat) (s : Nat × Nat) :
    (tRun ((true, v) :: tDataList vs) s).1 = v :=
  Eq.trans (run_data_ctrl vs (tStep true v s)) (step_ctrl_ctrl v s)

theorem data_only_cap_zero (vs : List Nat) :
    tCap (tRun (tDataList vs) (0, 0)) 7 = 0 := by
  rw [run_data_cap]
  exact cap_ne_zero 0 0 7 (by decide)

theorem broken_write_data_ctrl (v : Nat) (s : Nat × Nat) :
    (tStepBrokenWrite false v s).1 = v := rfl

theorem broken_guard_data_one (sc req : Nat) :
    tCapBrokenGuard (sc, req) req = 1 := by
  unfold tCapBrokenGuard
  exact ite_eq_left rfl

theorem witness_broken_write :
    tCap (tStepBrokenWrite false 7 (0, 0)) 7 = 1
      ∧ tCap (0, 0) 7 = 0 :=
  ⟨rfl, rfl⟩

theorem witness_broken_guard :
    tCapBrokenGuard (tStep false 7 (0, 0)) 7 = 1
      ∧ tCap (tStep false 7 (0, 0)) 7 = 0 :=
  ⟨rfl, rfl⟩

end VisualTaint
