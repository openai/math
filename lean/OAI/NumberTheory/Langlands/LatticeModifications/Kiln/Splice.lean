module

public import OAI.NumberTheory.Langlands.TFun.Bridle
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire

/-!
# Squares of multipliers across a tensor functor

Wire on parameter arbitrary; on carrier isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Mirror RotorSet
open scoped Ac

variable {K N : Ac.{0}} [Tensor K] [Tensor N] (F : TFun K N)

section
variable {X Y Z B D : K} {X' Y' Z' B' D' : N}
  {p : Mor (F X) X'} {q : Mor (F Y) Y'} {r : Mor (F Z) Z'}
  {b : Mor (F B) B'} {d : Mor (F D) D'}

def Splice (p : Mor (F X) X') (x : Spigot X) (x' : Spigot X') :=
  ∃ e, F.Matches e (F.pairWire p e) x.val x'.val ∧ e.IsIso

variable {F}

lemma pair_isIso (a : p.IsIso) (b : q.IsIso) : (F.pairWire p q).IsIso :=
  (F.mul ..).inv_isIso.seq (a.iso.tensor b.iso).hom_isIso

lemma plug_sq {f f'} (h : F.Matches (F.pairWire p q) r f f')
    {x x'} (u : F.Matches b (F.pairWire q d) x x') :
    F.Matches (F.pairWire p b) (F.pairWire r d) (Palet.plug x f) (Palet.plug x' f') :=
  (u.wl p).seq ((TFun.Matches.assoc F p q d).inv.seq (h.wr d))

lemma Splice.twine {x x' y y'} (h : Splice F p x x') (k : Splice F q y y')
    {f f'} (g : F.Matches (F.pairWire p q) r f f') :
    Splice F r (Spigot.twine f x y) (Spigot.twine f' x' y') := by
  obtain ⟨b,h,i⟩ := h
  obtain ⟨d,k,j⟩ := k
  exact ⟨_,(h.tensor k).seq ((TFun.Matches.assoc F p b _).seq
    (plug_sq g ((TFun.Matches.assoc F b q d).inv.seq
      (((TFun.Matches.braid F b q).wr d).seq (TFun.Matches.assoc F q b d))))),
    pair_isIso i j⟩

lemma pad_sq {x x'} (h : F.Matches b (F.pairWire p b) x x') (d : Mor (F D) D') :
    F.Matches (F.pairWire b d) (F.pairWire p (F.pairWire b d)) (pad x _) (pad x' _) :=
  (h.wr d).seq (TFun.Matches.assoc F p b d)

lemma last_sq {x x'} (h : F.Matches b (F.pairWire p b) x x') (d : Mor (F D) D') :
    F.Matches (F.pairWire d b) (F.pairWire p (F.pairWire d b)) (Mixer.last x _) (Mixer.last x' _) :=
  have e := TFun.Matches.braid F b d
  e.inv.seq ((pad_sq h d).seq (e.wl p))

lemma carries_sq {x x' y y' f f'} (i : b.IsIso)
    (g : F.Matches b d f f')
    (h : F.Matches b (F.pairWire p b) x x') (k : F.Matches d (F.pairWire p d) y y')
    (u : Carries f x y) : Carries f' x' y' :=
  (g.seq k).unique (h.seq (g.wl p)) i u

variable (F)

lemma flow_sq (p : Mor (F X) X') (x : Mor B X) :
    F.Matches (aid _) p x (F.map x ≫ₐ p) :=
  (Mor.aid_seq _).symm

lemma map_sq (x : Spigot X) :
    F.Matches (aid _) (F.pairWire (aid _) (aid _)) x.val (x.map F.toSTFun).val := by
  rw [TFun.pairWire,tMap_aid,Mor.seq_aid]
  exact flow_sq F _ _

lemma splice_open (p : Mor (F Y) Y') (x : Spigot X) (f : Mor X Y) {rank : N → ℝ}
    (hp : ∃ q, q ≫ₐ p = aid _) (hf : ∃ g, g ≫ₐ f = aid _)
    (hot : x.Hot) (one : rank (F x.carrier) = 1) :
    ∃ y, Fire.Open rank y ∧ Splice F p (x.post f) y := by
  obtain ⟨q,hq⟩ := hp
  obtain ⟨g,hg⟩ := hf
  have h : (q ≫ₐ F.map g) ≫ₐ (F.map f ≫ₐ p) = aid _ := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc (F.map _), ← F.map_seq, hg, F.map_aid,Mor.aid_seq,hq]
  exact ⟨_,⟨_, x.map F.toSTFun,_,⟨_,h⟩,⟨hot.map _,one⟩,rfl⟩,
    aid _,(map_sq F x).seq ((flow_sq F p f).wr _),(IsoA.refl _).hom_isIso⟩

end

variable {α : Type} {Y : α → K} {Y' : α → N}
  (p : ∀ i, Mor (F (Y i)) (Y' i)) (r : Mixer Y)

def lace : Mixer Y' where
  C := F r.C
  send i := F.map (r.send i) ≫ₐ F.pairWire (p i) (aid _)

lemma lace_sq (i) : F.Matches (aid _) (F.pairWire (p i) (aid _))
    (r.send i) ((lace F p r).send i) :=
  flow_sq F _ _

variable {F p r}

lemma Splice.split {j x x'} (s : Splice F (p j) x x')
    (h : r.Split j x) : (lace F p r).Split j x' := by
  obtain ⟨d,hd,i⟩ := s
  obtain ⟨B,e,c,h⟩ := h
  have ix (X : N) : (aid X).IsIso := (IsoA.refl _).hom_isIso
  have g := flow_sq F (F.pairWire (aid _) d) e.hom
  refine ⟨_, (g.iso (ix _) (pair_isIso (ix _) i) e.hom_isIso).iso,
    carries_sq (ix _) g (lace_sq ..) (last_sq hd _) c,?_⟩
  intro k n
  obtain ⟨w,cw⟩ := h k n
  exact ⟨_, carries_sq (ix _) g (lace_sq ..) (pad_sq (flow_sq ..) _) cw⟩

variable {C : Ac.{0}} [Abel C] [Measured C] (G : Palet N C)

lemma lace_one [BoardKit] [Finite α] {x : ∀ j, Spigot (Y j)}
    (h : ∀ j, G.rank (F (x j).carrier) = 1) :
    (Mixer.make x).Runs (fun X => G.rank (F X)) x :=
  BoardKit.make_runs
    { nonneg := fun _ => G.isRank.nonneg _
      iso := fun i => G.isRank.iso (F.map_isIso i.hom_isIso).iso
      bip := fun _ _ => (G.isRank.iso (F.bipIso ..)).trans (G.isRank.bip ..)
      tensor := fun _ _ => (G.isRank.iso (F.mul ..).symm).trans (G.isRank.tensor ..) }
    ((G.isRank.iso F.unit.symm).trans G.unit_rank) h

lemma lace_make [BoardKit] [Finite α] {x : ∀ j, Spigot (Y j)} {y : ∀ j, Spigot (Y' j)}
    (h : ∀ j, G.rank (F (x j).carrier) = 1)
    (g : ∀ j, Splice F (p j) (x j) (y j)) :
    (lace F p (.make x)).Runs G.rank y where
  one := (lace_one G h).one
  single j := by
    obtain ⟨_,_,e⟩ := g j
    exact (G.isRank.iso e.iso.symm).trans (h j)
  split j := (g j).split ((lace_one G h).split j)

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
