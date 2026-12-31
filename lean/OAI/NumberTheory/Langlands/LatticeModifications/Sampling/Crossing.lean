module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Entered
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ReadyDesk
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.CompatibleRoot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dest
import OAI.NumberTheory.Langlands.EtaleLift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb

/-! # Changing frames under a lamp -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}

variable {f g : C.Framed} {z w : F.Vec σ} {x : X}

namespace World.Compatible

omit [NeZero O.level]

lemma pairs (c : W.Compatible ct P) (s : W.Valid)
    (hf : W.has f z x) (hg : W.has g w x) (ℓ : D.Stone) :
    ∃ a, P.Connects (ct.pt ℓ f z) (ct.pt ℓ g w) a := by
  obtain ⟨u,e⟩ := Scene.Framed.exists_act ((s.eq hf).symm.trans (s.eq hg))
  obtain ⟨a,h,rfl⟩ := (C.clutch ct.scene).changeActor_surj u
  exact ⟨_,c ℓ hf hg h e⟩

lemma match_root (c : W.Compatible ct P) (s : W.Valid)
    (hf : W.has f z x) (hg : W.has g w x) (e : f.pilot.badge = g.pilot.badge)
    (ℓ : D.Stone) :
    ct.root ℓ f z = ct.root ℓ g w := by
  obtain ⟨a,h,q⟩ := c.common s ℓ hf hg
  have : a = 1 := f.pilot.badge.freely
    (((congrArg RootPt.badge q).trans e.symm).trans f.pilot.badge.act_one.symm)
  subst a
  exact (ct.root ..).act_one.symm.trans q

end World.Compatible


lemma Lantern.Hosts.unique {a b : l.lift F} {y}
    (ha : l.Hosts y a) (hb : l.Hosts y b) : a = b := by
  have : IsLocalHom F.red.hom.toRingHom := ⟨F.local_red.map_nonunit⟩
  exact l.face.chart.etale.etale_injective_local F.red (ha.2.trans hb.2.symm)
    (ha.1.trans hb.1.symm)

namespace Wick

def Reads (k : Wick l) (ct : Y.Activation r C) (ℓ : D.Stone) (q : ℝ) (v : Vec d F.K)
    (f : C.Framed) (z : F.Vec σ) : Prop :=
  f.pilot.badge = l.root.badge ∧ k.Entered q (ct.pt ℓ f z) v

variable {k : Wick l} {q q' : ℝ} {v v' : Vec d F.K}

lemma Reads.mono (h : k.Reads ct ℓ q v f z) (le : q ≤ q') : k.Reads ct ℓ q' v f z :=
  ⟨h.1,h.2.mono le⟩

lemma Reads.root (h : k.Reads ct ℓ q v f z) : ct.root ℓ f z = l.root :=
  RootPt.ext h.1 (Y.spIncl_injective ((ct.red ..).symm.trans h.2.red))

lemma Reads.event (h : k.Reads ct ℓ q v f z) : ℓ ∈ l.root.event r :=
  h.root ▸ ct.event ..

lemma Reads.lead (h : k.Reads ct ℓ q v f z) (h' : k.Reads ct ℓ q' v' f z) :
    Lead v v' := by
  obtain ⟨_,a,ha,e,-⟩ := h
  obtain ⟨_,b,hb,e',-⟩ := h'
  obtain rfl := ha.unique hb
  exact e.trans e'.symm

def Crosses (k : Wick l) (W : World C σ X) (ct : Y.Activation r C) (Ω : Set (Vec d ℝ)) :
    Prop :=
  ∀ ⦃ℓ v f z g w x⦄, k.Reads ct ℓ k.bright v f z → heights v ∈ Ω →
    W.has f z x → W.has g w x → g.pilot.badge = l.root.badge →
      k.Reads ct ℓ k.dim v g w

lemma crosses (h : k.Lit P Z) (c : W.Compatible ct P) (s : W.Valid)
    {Z'} (dsk : Desk P Z' B N) (inZ : k.aura (F:=F) ⊆ Z') (inB : l.face ∈ B)
    {Ω} (level : ∀ t ∈ Ω, N.Level d t) :
    k.Crosses W ct Ω := by
  intro ℓ v f z g w x read ht hf hg b
  have e := (c.match_root s hf hg (read.1.trans b.symm) ℓ).symm.trans read.root
  obtain ⟨p,hp,u,L⟩ := read.2
  obtain ⟨r,hr⟩ := l.hosts _ ((ct.red ..).trans (congrArg _ (congrArg RootPt.pt e)))
  obtain ⟨_,back⟩ := c.pairs s hg hf ℓ
  obtain ⟨_,next⟩ := c.pairs s hf hg ℓ
  rw [← hp.2,← hr.2] at back next
  have M := h.fades back L
  have twin := dsk.twin inB inB (inZ ⟨r,rfl,M⟩) next
  have tall i : Real.exp (-heights v i) = ‖l.notes p i‖ :=
    (exp_heights u.ne i).trans (u.norm i)
  have a := twin.lead (hp.1.trans hr.1.symm) (level _ ht) (fun i => (tall i).ge)

  refine ⟨b,r,hr,u.trans (fun i => ?_),M⟩
  rw [norm_sub_rev,← tall]
  exact a i

end Wick
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
