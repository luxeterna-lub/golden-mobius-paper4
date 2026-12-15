"""Vector figure. Python and matplotlib. Values are analytic, not fitted."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as p
import numpy as np
p.rcParams.update({'font.family':'DejaVu Sans','font.size':8,'pdf.fonttype':42})
fig,ax=p.subplots(figsize=(6.35,1.85))
T=.694204549559793
d=1-3*(9+np.sqrt(5))/38
k=np.linspace(0,1,1001); u=1/np.sqrt(5)
x=np.r_[k[k<T],T,k[k>T]]; v=4*d*np.sinc(d*x)
ax.axvspan(0,T,color='#e9f4f3',lw=0)
ax.axhline(u,color='#12605D',lw=2.2)
ax.plot(x,np.minimum(u,v),ls=(0,(3,2)),color='#c44d28',lw=1.6)
ax.plot(x[x<=T],v[x<=T],lw=.9,color='#a65534',ls=':')
ax.vlines(T,.4419,u,ls=(0,(2,2)),color='#4f5a60',lw=1)
ax.plot([T],[u],'o',color='#c44d28',markersize=4)
ax.text(.2,.44822,'Four pairs tie',color='#155550',weight='bold',fontsize=9)
ax.text(.723,.44822,'Three pairs tie',color='#155550',weight='bold',fontsize=9)
ax.text(.018,.45015,'Four-point constraint',color='#924729')
ax.text(.46,.4425,'Transition at 0.69420',color='#464b54',ha='center')
ax.text(.987,.4424,'106.447°',color='#aa3d19',ha='right',va='top')
ax.set(xlim=(0,1),ylim=(.44135,.4522))
ax.set_xticks([0,.25,.5,.75,1],['0   Arc','0.25','0.50','0.75','1   Chord'])
ax.set_yticks([.442,.444,.4472135955,.450],['0.442','0.444','0.447214','0.450'])
for k,s in ax.spines.items():
 s.set_visible(k in ['left','bottom']);s.set_color('#95a4a5');s.set_linewidth(.65)
ax.tick_params(axis='both',colors='#394351',length=2)
fig.subplots_adjust(left=.103,right=.952,bottom=.17,top=.965)
fig.savefig('transition.pdf',metadata={'CreationDate':None,'ModDate':None})
