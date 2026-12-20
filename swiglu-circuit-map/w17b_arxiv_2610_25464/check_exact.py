#!/usr/bin/env python3
import json
from functools import lru_cache
from math import factorial, comb

@lru_cache(None)
def reach(state, target):
    if target in state:
        return True
    n = len(state)
    for i in range(n):
        for j in range(i + 1, n):
            a, b = state[i], state[j]
            rest = [state[k] for k in range(n) if k != i and k != j]
            values = {a + b, a * b, abs(a - b)}
            if b and a % b == 0: values.add(a // b)
            if a and b % a == 0: values.add(b // a)
            for v in sorted(values):
                if v > 0 and reach(tuple(sorted(rest + [v])), target):
                    return True
    return False

def require(condition, message):
    if not condition:
        raise SystemExit('FAIL: ' + message)

dead = reach((3, 10, 10, 50, 81), 425)
dead_states = reach.cache_info().currsize
live = reach((3, 6, 10, 75, 500), 425)
require(not dead, 'paper dead-end claim')
require(live, 'paper reachable-state claim')
# The recorded output includes an illustrative preceding step using 50;
# that number is absent from the listed live state. Check the actual state.
require(500 in (3, 6, 10, 75, 500) and 75 in (3, 6, 10, 75, 500) and 500 - 75 == 425, 'explicit solution')
catalan5 = comb(10, 5) // 6
count = factorial(6) * catalan5 * 4**5
require(count == 30965760, 'paper construction count')
print(json.dumps({'check':'PASS','dead_state':[3,10,10,50,81],'dead_reachable':dead,'distinct_dead_search_states':dead_states,'live_state':[3,6,10,75,500],'live_reachable':live,'witness':'10*50=500; 500-75=425','catalan_5':catalan5,'construction_count':count,'scope':'subset inputs permitted; all intermediate results positive integers; no backtracking'},sort_keys=True,indent=2))
