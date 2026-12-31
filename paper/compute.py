from ouropen_emit import Emitter

out = Emitter()
degree = 6
edges = set()
for copy in range(degree):
    for i in range(degree):
        for j in range(degree):
            if i or j:
                edges.add(((0, copy, i), (1, copy, j)))
    edges.add(((0,), (1, copy, 0)))
    edges.add(((0, copy, 0), (1,)))
vertices = {v for pair in edges for v in pair}
out.check('regular', all(sum(v in e for e in edges) == degree
                         for v in vertices))
out.emit('order', len(vertices))
out.save()
