module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.SharpCut
import OAI.NumberTheory.Langlands.FundamentalCurve.CornerBasic

/-! # Realizing commuting units on fork splits -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open Filter Topology
open scoped Ac
open Shadow Wires
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}

variable {R : Type} [CommRing R] [Algebra k R]
variable {ρ σ τ : R →ₐ[k] d.R} [W.Laws]

lemma tripleLift_exists (h : F.Good s)
    (hρ : ∀ x, s.rat (ρ x))
    {B : Frame.Block P} (hb : Valid B)
    {f : Mor B.u.obj B.u.obj} (hk : B.fork.IsKernel f)
    {b : R} (hf : ρ b = F.put B.u f)
    {I : Finset P.I}
    (t : ∀ x, ρ x ∈ d.onWord I → ∃ g, ρ x = F.put B.u g ∧
      σ x = F.put B.v (B.ker.read g) ∧ τ x = F.put B.w (B.quot.read g))
    {u : Rˣ} (hu : ρ u ∈ d.onWord I) (hi : ρ (u⁻¹ : Rˣ) ∈ d.onWord I) :
    Nonempty (TripleLift F B ρ σ τ u) := by
  obtain ⟨g,hg,hgσ,hgτ⟩ := t _ hu
  obtain ⟨gi,hgi,hgiσ,hgiτ⟩ := t _ hi
  have comm : f ≫ₐ g = g ≫ₐ f := by
    apply h.inj
    rw [h.seq, h.seq, ← hf, ← hg, ← map_mul, ← map_mul, mul_comm]
  have rg : W.score.rat g := (h.pres _).rat_iff.mp (hg ▸ hρ _)
  have rk := W.seq.rat hb.ker.i.rat (W.seq.rat rg hb.ker.p.rat)
  have rq := W.seq.rat hb.quot.i.rat (W.seq.rat rg hb.quot.p.rat)
  have sub := hk.isSub comm.symm
  have sk := sub.eq.symm
  have sq := (B.fork.ker_isSub_iff_quot_isQuot.mp sub).eq
  exact ⟨⟨Lift.make h g gi rg hg.symm hgi.symm,
    Lift.make h (B.ker.read g) _ rk hgσ.symm hgiσ.symm,
    Lift.make h (B.quot.read g) _ rq hgτ.symm hgiτ.symm, sk, sq⟩⟩

omit [W.Laws] in
private lemma two (x y : d.R) : ∃ I, x ∈ d.onWord I ∧ y ∈ d.onWord I := by
  classical
  obtain ⟨I,hx⟩ := d.cover x
  obtain ⟨J,hy⟩ := d.cover y
  exact ⟨I ∪ J, d.mono Finset.subset_union_left hx, d.mono Finset.subset_union_right hy⟩

lemma sharp_relation (h : F.Good s) (hw : Hereditary W) :
    F.ApartRelation s (Frame.Sharp s) where
  sharp := id
  split := by
    classical
    intro A _ _ ρ σ τ b u v hρ hsp hs
    obtain ⟨I,h₁,h₂⟩ := two (ρ u) (ρ (u⁻¹ : Aˣ))
    obtain ⟨J,h₃,h₄⟩ := two (ρ v) (ρ (v⁻¹ : Aˣ))
    obtain ⟨B,f,_,hf,hk,hb,t⟩ := hsp.joint (I ∪ J)
    obtain ⟨x⟩ := tripleLift_exists h hρ hb hk hf t (u := u)
      (d.mono Finset.subset_union_left h₁) (d.mono Finset.subset_union_left h₂)
    obtain ⟨y⟩ := tripleLift_exists h hρ hb hk hf t (u := v)
      (d.mono Finset.subset_union_right h₃) (d.mono Finset.subset_union_right h₄)
    exact TripleLift.split h hw hb x y hs

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
