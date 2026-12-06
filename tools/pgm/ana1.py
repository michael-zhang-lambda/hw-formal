import cols, collections
C = cols.col
N = len(cols.data) // cols.B
lead = C('v_RXW_LEAD'); txl = C('v_TXW_LEAD')
inq = {X: C(f'a_q_{X}') for X in ('SN', 'NR', 'RN', 'NS')}
size = {X: C(f'v_{X}_size') for X in ('SN', 'NR', 'RN', 'NS')}
res = collections.Counter()
for X in ('SN', 'NR'):
    ty = [C(f'v_buf_0_{X}_{k}') for k in range(5)]; sq = [C(f'v_buf_1_{X}_{k}') for k in range(5)]; tm = [C(f'v_{X}_time_{k}') for k in range(5)]
    for i in range(N):
        if inq[X][i]: continue  # only when the queue process is idle (state q)
        for k in range(size[X][i]):
            t = ty[k][i]
            if t in (6, 3): res[(X, k, t, sq[k][i] - lead[i])] += 1
for key in sorted(res): print(key, res[key])
