import pickle, sys
a=pickle.load(open(sys.argv[1],'rb')); b=set(map(repr,pickle.load(open(sys.argv[1].replace('.pkl','.pruned.pkl'),'rb'))))
miss=[a[i] for i,p in enumerate(a) if repr(p) not in b]
pickle.dump(miss,open('miss.pkl','wb')); print(len(miss))
