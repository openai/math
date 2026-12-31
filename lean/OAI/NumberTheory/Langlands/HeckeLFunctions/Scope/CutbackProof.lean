module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Dress
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Cutback
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Rank
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Cylinder
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph

/-!
# Scope cutbacks via transverse projections
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open scoped Ac

variable {C : Ac.{0}} [Tensor C] (S : Scope C) [S.sys.HasTransverse]
  {X Y : C}

lemma trim (f : S.A X Y) :
    ∃ (V Q : C) (p : Mor (Y ⊗ₒ V) Q),
      S.sys.mass V = 1 ∧ S.sys.mass Q = S.rank f ∧
      S.rank (f ▷ₐ S.i V ≫ₐ S.i.map p) = S.rank f := by
  obtain ⟨Z,hz⟩ := S.sys.exists_mass _ (S.rank_nonneg f)
  obtain ⟨V,p,hv,hp⟩ := S.sys.transverse Y Z
  refine ⟨V,_,p,hv,by rw [S.sys.mass_tensor,hv,mul_one,hz],?_⟩
  have h := hp (S.push f ⊤)
  erw [S.cyl_push, S.sys.ten.cyl_top, ← S.rank_eq, hz, min_self] at h
  erw [S.rank_eq, S.push_seq]
  exact h

lemma fill (f : S.A X Y) :
    ∃ (V K : C) (p : Mor (X ⊗ₒ V) K),
      S.sys.mass V = 1 ∧ S.sys.mass K = rk (S.null f) ∧
      S.rank (Y := bip K (Y ⊗ₒ V)) (bip.lift (S.i.map p) (f ▷ₐ S.i V)) =
        S.sys.mass (X ⊗ₒ V) := by
  have h : 0 ≤ rk (S.null f) := (len S.D).sb_nonneg (S.sub (S.null f))
  obtain ⟨Z,hz⟩ := S.sys.exists_mass _ h
  obtain ⟨V,p,hv,hp⟩ := S.sys.transverse X Z
  refine ⟨V,_,p,hv,by rw [S.sys.mass_tensor,hv,mul_one,hz], S.full_lift _ _ ?_⟩
  rw [S.push_map, ← S.cyl_null, hp, S.sys.rk_cyl, hv, mul_one, hz, min_self]

open FundamentalCurve Wires

variable {S} {G : Ground} {A : Arena G} {k : Type} [Field k]
  (d : S.Dress A k) [d.W.Laws]

public theorem Dress.cutback
    (rat : ∀ {X Y : C} (p : Mor X Y), d.W.rat (S.i.map p)) :
    d.W.Cutback where
  cancel {X Y Z U} {f p} g h :=
    S.cancel g ((d.rank _).symm.trans (h.trans (d.rank _)))
  trim {X Y} f := by
    obtain ⟨V,Q,p,hv,hq,hp⟩ := S.trim f
    exact ⟨S.i V,S.i Q, S.i.map p, (d.size V).trans hv, rat p,
      ((d.size Q).trans hq).trans (d.rank f).symm,
      ((d.rank _).trans hp).trans (d.rank f).symm⟩
  fill := by
    rintro (X Y : C) f hf
    obtain ⟨V,K,p,hv,hk,hp⟩ := S.fill f
    have r := ((d.rank f).symm.trans hf).trans (d.size Y)
    have hd : d.W.size (bip (S.i K) (S.i Y ⊗ₒ S.i V)) = S.sys.mass (X ⊗ₒ V) := by
      rw [d.W.size_bip, d.size]
      have h : d.W.size (S.i Y ⊗ₒ S.i V) = S.sys.mass (Y ⊗ₒ V) := d.size _
      rw [h, hk, S.sys.mass_tensor, S.sys.mass_tensor, hv, mul_one, mul_one,
        add_comm, ← r, S.rank_add_null]
    let g := bip.lift (S.i.map p) (f ▷ₐ S.i V)
    have hr : d.W.rank g = S.sys.mass (X ⊗ₒ V) := (d.rank g).trans hp
    obtain ⟨i,hi⟩ := rank_full (W := d.W) (f := g)
      (hr.trans (d.size (X ⊗ₒ V)).symm) (hr.trans hd.symm)
    exact ⟨S.i V,S.i K,S.i.map p,i,(d.size V).trans hv, rat p, hi⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
