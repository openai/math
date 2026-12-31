module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Banner
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight.SightAlgebra
import OAI.NumberTheory.Langlands.SpreeWhisk
import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! # Releasing a banner -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud.Spree
open scoped Ac

lemma Covers.conj_invol {A B : Cloud} {F : AF A.N B.N} {s : A.Spree B F} {d X}
    {f u : Mor (A.W.eval d X) (A.W.eval d X)} (h : s.Covers d f) (hu : s.Print d u)
    (e : u ≫ₐ u = aid _) :
    s.Covers d (u ≫ₐ f ≫ₐ u) := by
  obtain ⟨g,k⟩ := h.print
  obtain ⟨v,r⟩ := hu
  have t := r.seq r
  rw [e] at t
  have m := t.unique (s.rel_aid d X)
  have iu : u.IsIso := ⟨u,e,e⟩
  have iv : v.IsIso := ⟨v,m,m⟩
  rw [(r.seq (k.seq r)).covers_iff_rk,
    Length.rk_epic_seq _ iu.epic, Length.rk_epic_seq _ iv.epic,
    Length.rk_seq_monic _ _ iu.monic, Length.rk_seq_monic _ _ iv.monic]
  exact k.covers_iff_rk.mp h

end OAI.NumberTheory.Langlands.Cloud.Spree

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low Display

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
  {R : Stage B}

namespace Theater.Back

variable [U.CI] {T : Theater L R} (k : T.Back)
  {X Y : (L.rig U).actor.op.N}

abbrev unroll (A : Cloud) {X E} (f : A.W.Mat X X) (s : A.W.Mat E E) :
    A.W.Mat (X ⊗ₒ E) (X ⊗ₒ E) :=
  A.R.active.wl X s ≫ₐ A.R.active.wr f E ≫ₐ A.R.active.wl X s

variable {k} {h : L.Valid P} {d : ℝ} {f : (L.rig U).actor.op.W.Mat X X}
  {fs : Scroll B U D X X}

lemma Banner.by_cc (b : k.Banner h d f fs)
    {E} (s : (L.rig U).actor.op.W.Mat E E) (ss : Scroll B U D E E)
    (hs : s ≫ₐ s = aid _)
    (m : ∀ {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) (z : a.Ends J),
      (k.sight h r z).MatchesMat d s (fun j => ss (r j) (z j))) :
    k.Banner h d (unroll _ f s) (fun i y => unroll B.op (fs i y) (ss i y)) where
  print r z :=
    ((m r z).wl X).seq (((b.print r z).wr E).seq ((m r z).wl X))
  cover r z := by
    unfold unroll
    rw [Wires.coeff_seq,Wires.coeff_seq,Wires.Running.coeff_wr]
    refine Cloud.Spree.Covers.conj_invol ?_ ((m r z).wl X).rel.print ?_
    · exact (b.cover r z).wr (s := (k.train h r z).s)
        (Z := E) (T := route B r E) (e := AI.refl _) ((k.train h r z).whisk E)
    · rw [← Wires.coeff_seq,← Active.wl_seq,hs,Active.wl_aid,Wires.coeff_aid]

end Theater.Back
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
