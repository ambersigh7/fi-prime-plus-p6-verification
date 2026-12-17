"""Check optimality of the reported gap and square-root starting points."""
from summary import witnesses,require,combinations,isqrt


def can(rows,k):
    return any(len({r[3] for r in group})==k and
               len({r[i] for r in group for i in (1,2,4)})==3*k
               for group in combinations(rows,k))


for k,x,gap,last in [(3,881229933422,627060,234740750858),
                      (4,791526951482,691416,301780829852),
                      (5,700497511622,756756,392523023168),
                      (6,941240144708,840330,519569882432)]:
    print("quota",k)
    for target,bound in [(x,gap),(last,isqrt(last))]:
        rows=witnesses(target,bound)
        print("X",target,"gap",bound,"candidates",len(rows),"success",can(rows,k))
        for row in rows:
            print(*row)
        if target==x:
            require(can(rows,k) and not can([row for row in rows if row[0]<gap],k),x)
        else:
            require(not can(rows,k),last)
print("OK")
