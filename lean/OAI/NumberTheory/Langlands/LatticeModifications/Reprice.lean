module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Credit

/-!
# Restricting to fewer yaw prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply

variable {I D D' ι ι' : Type} {M : Machine I} {s : Station I} {n : ℕ}
variable [AddCommGroup D] [AddCommGroup D']

namespace PIT

def Duplex.reprice {p : Lamps M} (φ : D →+ D') (d : Duplex p D') : Duplex p D where
  zone x a := d.zone x (φ a)
  cut a := d.cut (φ a)

def Office.reprice (φ : D →+ D') (o : Office M D') : Office M D where
  toViewer := o.toViewer
  duo := o.duo.reprice φ

def Entry.reprice (φ : D →+ D') (e : Entry I D) : Entry I D' :=
  ⟨e.width,e.year,φ e.yaw⟩

def Schedule.reprice (φ : D →+ D') (p : Schedule M D') : Schedule M D where
  admits fee := p.admits (fee.reprice φ)

structure Heading.Reprices (φ : D →+ D') (h : Heading D ι) (h' : Heading D' ι') : Prop where
  eff {a} : h.eff a → h'.eff (φ a)
  live {x a} : h.live x a → h'.live x (φ a)

variable {φ : D →+ D'} {h : Heading D ι} {h' : Heading D' ι'}
    (g : h.Reprices φ h') {o : Office M D'} {b : D}

namespace Duplex

variable {p : Lamps M} {d : Duplex p D'}

lemma Raises.reprice {y} (t : d.Raises y (φ b)) :
    (d.reprice φ).Raises y b := by
  intro x a z
  change d.zone _ _
  rw [map_add]
  exact t _ _ z

lemma Pays.reprice {y P k} (t : d.Pays s y (φ b) P k) :
    (d.reprice φ).Pays s y b P k where
  raises := t.raises.reprice
  free z := t.free z
  blend z c := by
    simpa only [Duplex.reprice,map_add] using t.blend z c

include g

lemma Regular.reprice (t : d.Regular s h') :
    (d.reprice φ).Regular s h where
  white z := t.white z
  zone l := t.zone (g.live l)
  low z := t.low z
  anti z z' r := t.anti z z' (by rw [Heading.relax,← map_sub]; exact g.eff r)
  kill l := t.kill (g.live l)
  bounded l := t.bounded (g.live l)
  stretch _ _ := t.stretch _ _
  sales y b l c := (t.sales y _ (g.live l) c).reprice

end Duplex

include g

lemma Sun.Pays.reprice {c : Sun M} {k} (t : c.Pays s h' o (φ b) k) :
    c.Pays s h (o.reprice φ) b k where
  raises := t.raises.reprice
  sends z k := by
    simp only [Office.reprice,Duplex.reprice,map_add]
    exact t.sends z k
  kills z := t.kills z
  epi l l' := by
    have l'' := g.live l'
    rw [map_add] at l''
    simp only [Office.reprice,Duplex.reprice,Duplex.hi,Duplex.lo,map_add]
    exact t.epi (g.live l) l''
  mono l l' := by
    have l'' := g.live l'
    rw [map_add] at l''
    simp only [Office.reprice,Duplex.reprice,Duplex.hi,Duplex.lo,map_add]
    exact t.mono (g.live l) l''

lemma Office.Separates.reprice {d : Fin n → D} {scopeY}
    (t : o.Separates s scopeY h' (fun i => φ (d i)))
    (eff : ∀ i, h.eff (d i)) :
    (o.reprice φ).Separates s scopeY h d where
  eff := eff
  sep {x a} l := by
    have e (w) : φ (a + wane d w) = φ a + wane (fun i => φ (d i)) w := by
      simp [wane,apply_ite φ]
    simp only [Office.reprice,Duplex.reprice,Duplex.hi,Duplex.lo,e]
    exact t.sep (fun w => by rw [← e]; exact g.live (l w))

lemma WalksFee.reprice {p : Lamps M} {d : Duplex p D'}
    {Y : Fin n → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E}
    {w} (t : WalksFee s d h' w (φ b) f) :
    WalksFee s (d.reprice φ) h w b f where
  plain := t.plain
  raises := t.raises.reprice
  pay z j c := by
    simp only [Duplex.reprice,map_add]
    exact t.pay z j c
  cube x a l := by
    simp only [Duplex.reprice,Duplex.hi,Duplex.lo,map_add,map_nsmul]
    exact t.cube x (φ a) (fun v => by simpa using g.live (l v))

omit g in
lemma Schedule.SetUp.reprice
    {fee : Entry I D} {Y : Fin n → I → Tokens} {E : Battery M}
    (t : SetUp s fee Y E) :
    SetUp s (fee.reprice φ) Y E :=
  ⟨t.nonneg,t.approaches,t.disj,t.pay,t.rank,t.usage⟩

lemma Schedule.Paid.reprice {p : Schedule M D'} (t : p.Paid s h' o) :
    (p.reprice φ).Paid s h (o.reprice φ) := by
  intro _ fee _ _ f setup paid
  exact WalksFee.reprice g (t (fee.reprice φ) f setup.reprice paid)

omit g

lemma Schedule.Scheduled.pull {p : Schedule M D'} {fee : Entry I D} {q : Motion M n}
    (t : p.Scheduled s (fee.reprice φ) q) :
    (p.reprice φ).Scheduled s fee q := by
  obtain ⟨Y,⟨u,v,w,x,r⟩,⟨a,b,c,d,e,f⟩,rest⟩ := t
  exact ⟨Y,⟨u,v,w,x,r⟩,⟨a,b,c,d,e,f⟩,rest⟩

end PIT

namespace Teller

@[instance_reducible]
def reprice (φ : D →+ D') (t : Teller M D') : Teller M D where
  schedule := t.schedule.reprice φ
  emits a := t.emits (φ a)

variable [Module ℚ D] [Module ℚ D']
    {φ : D →+ D'} {t : Teller M D'} {w : Wharf M} {x : Qty} {b : D} {p : Forge M}

lemma reprice_rate (a : ℚ) :
    (rate (I := I) x b a).reprice φ = rate x (φ b) a :=
  Entry.ext rfl rfl (map_rat_smul φ a b)

lemma slice_rate {E k r q} (b' : D') (h : p.Slice s E k (rate x b) r q) :
    p.Slice s E k (rate x b') r q := by
  obtain ⟨Y,⟨u,v,w,x,r⟩,⟨a,b,c,d,e,f⟩,rest⟩ := h
  exact ⟨Y,⟨u,v,w,x,r⟩,⟨a,b,c,d,e,f⟩,rest⟩

lemma Funds.reprice {dim} (h : t.Funds w dim x (φ b) p) :
    (t.reprice φ).Funds w dim x b p where
  steps := h.steps
  axis := ⟨h.axis.nonneg,h.axis.supports,h.axis.width,h.axis.year⟩
  stocks := h.stocks
  early := h.early
  honors E e := by
    obtain ⟨_,hg,f⟩ := h.honors E e
    refine ⟨_,hg,?_⟩
    intro k g slow r hr q sli
    obtain ⟨q',sched,matchQ⟩ := f k g slow r hr q (slice_rate _ sli)
    refine ⟨q', Schedule.Scheduled.pull ?_,matchQ⟩
    rwa [reprice_rate]

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
