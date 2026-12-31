def step(table, state, public, secret):
    entry = table >> 2 * (4 * state + 2 * public + secret)
    return entry & 1, entry >> 1 & 1


OLD, NEW = 43710, 17930

print("secret  old output  state kept  new output, fresh  new output, state kept")
for secret in (0, 1):
    kept, old_output = step(OLD, 0, 0, secret)
    _, fresh = step(NEW, 0, 0, secret)
    _, switched = step(NEW, kept, 0, secret)
    print(f"{secret:>6}{old_output:>12}{kept:>12}{fresh:>19}{switched:>24}")
