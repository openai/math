module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Margin.Locus

/-!
# Hasse powers in the presence of a graph
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG Space _root_.CategoryTheory
open scoped TensorProduct

namespace Action
open GhostSystem.Lat

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p]
    {X : Space k} {G : GD X} {s : GhostSystem p G n}
    {F : Action s D} {L : s.Lat} {σ : Sig b n}
    {A : CommAlgCat.{0} k}

lemma mem_nonvanish [IsDomain A] [IsLocalRing A] (P : QC.Line X) (s : P.sheaf.Sec) (x : X A) :
    point x ⊥ ∈ s.nonvanishing ↔ s.eval x ≠ 0 := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty P x
  rw [s.point_mem_nonvanishing_frame e]
  exact map_ne_zero_iff e.coeffL e.coeffL.injective

namespace Display
open Finset
variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]
  (z : F.Display L σ)

def stamp (i j) :=
  Comparator.stamp (z.C_step i j) (z.U_step i j) (z.enter ..) (z.C_le ..)

variable (w : σ.Weights (p^D))

def feeds (t : (i : σ.State) × Fin (w.w i) × Fin (2*b)) := z.stamp t.1 t.2.2

variable {z w} {m : Ink G}

lemma cls [RelPicAPI p k] (h : F.Margin L b) (hq : 1 < p^D)
    (hm : Ink.Matches (z.feeds w) univ m) :
    (1 : ℚ) ⊗ₜ[ℤ] m.line.cls = w.N • (F.back L).relPic L := by
  rw [hm.cls, TensorProduct.tmul_sum, Fintype.sum_sigma, ← z.diff_mass h hq w]
  simp only [Fintype.sum_prod_type,feeds,stamp,Comparator.class_stamp,sum_const,
    card_univ,Fintype.card_fin,diff]

lemma live [IsDomain A] [IsLocalRing A] (hm : Ink.Matches (z.feeds w) univ m) (x : X A) :
    m.live x ↔ ∀ i j, (z.stamp i j).live x := by
  rw [hm.live x]
  exact ⟨fun h i j => h ⟨i,⟨0,w.pos i⟩,j⟩ (mem_univ _),
   fun h _ _ => h _ _⟩

lemma nonvanish [FlagAPI] (h : F.Margin L b) (hm : Ink.Matches (z.feeds w) univ m) :
    m.sec.nonvanishing = F.locus L σ := by
  ext t
  obtain ⟨_,_,_,_,_,x,rfl⟩ := pointPerfect p t
  rw [mem_nonvanish m.line.val, h.locus_field]
  change m.live x ↔ _
  rw [live hm]
  simp only [stamp,Comparator.live_iff _ _ _ _ x (Field.toIsField _)]
  change (z.graph x).Full ↔ _
  exact ⟨fun hx => ⟨_,hx⟩, fun hx => hx.full (h.point x) _⟩

lemma priced [PerfectRing A p] [IsDomain A] [IsLocalRing A]
    (hq : 2*b+1 < p^D) (hm : Ink.Matches (z.feeds w) univ m)
    (x : X A) (hx : m.live x) {v : A → ℝ} (hv : Cost v) :
    ∃ r : (F.pair L x).Price σ v,
      m.fee x v = w.N * (((p : ℝ)^D-1)/p^D * r.budget.normal) := by
  have hl := (live hm x).mp hx
  obtain ⟨B,e⟩ := σ.exists_budget ((p:ℝ)^D) (by exact_mod_cast hq)
    (fun i j => (z.stamp i j).fee x v) (fun _ _ => Ink.fee_nonneg _ x hv (hl _ _))
  refine ⟨⟨z.graph x,B,?_⟩,?_⟩
  · intro i j
    rw [e]
    exact (Comparator.bill (z.C_step i j) (z.U_step i j) (z.enter ..) (z.C_le ..)
      x hv (hl _ _)).some
  · change _ = _ * (_ * B.normal)
    have q : (1 : ℝ) < (p : ℝ)^D := by exact_mod_cast (show 1 < p^D by omega)
    rw [hm.fee x hv hx,Fintype.sum_sigma,← w.average_fee B q (by simp),e]
    simp only [Fintype.sum_prod_type,feeds,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma exists_seal [FlagAPI] [RelPicAPI p k] (z : F.Display L σ)
    (h : F.Margin L b) (hq : 2*b < p^D)
    (P : ELine G) (c : ℚ) (hc : 0 < c)
    (hr : (1 : ℚ) ⊗ₜ[ℤ] P.cls = c • F.root L) :
    Nonempty (F.Seal L σ P c) := by
  obtain ⟨w⟩ := σ.weights hq
  obtain ⟨m,hm⟩ := Ink.matches_sum (z.feeds w) univ
  have q : 1 < p^D := by have := h.pos; omega
  have qq : (1 : ℚ) < (p : ℚ)^D := by exact_mod_cast q
  have nn : (0 : ℚ) < w.N := by exact_mod_cast w.N_pos
  let a := c * ((p : ℚ)^D / (p^D - 1)) / w.N
  have pa : 0 < a := div_pos (mul_pos hc
    (div_pos (zero_lt_one.trans qq) (sub_pos.mpr qq))) nn
  have he : (1 : ℚ) ⊗ₜ[ℤ] P.cls = a • ((1 : ℚ) ⊗ₜ[ℤ] m.line.cls) := by
    rw [hr,root,cls h q hm,← Nat.cast_smul_eq_nsmul ℚ,← mul_smul,← mul_smul,
        show a * w.N = _ from div_mul_cancel₀ _ nn.ne']
  obtain ⟨d,r,hd,er,s,built⟩ := m.realize P a pa he
  refine ⟨⟨d,hd,s,built.inv,?_,?_⟩⟩
  · rw [← nonvanish h hm]
    ext t
    obtain ⟨_,_,_,_,_,x,rfl⟩ := pointPerfect p t
    rw [mem_nonvanish (P.pow d).val, mem_nonvanish m.line.val]
    exact built.live x
  · intro hq A _ _ _ x hx v hv
    have hm' : m.live x := by
      rw [← nonvanish h hm, mem_nonvanish m.line.val] at hx
      exact hx
    obtain ⟨t,et⟩ := priced hq hm x hm' hv
    refine ⟨t,fun e => ?_⟩
    have eq := congrArg (fun y : ℚ => (y : ℝ)) er
    dsimp [a] at eq
    push_cast at eq
    have qp : (1 : ℝ) < (p : ℝ)^D := by exact_mod_cast q
    have ne := (sub_pos.mpr qp).ne'
    have q0 := (zero_lt_one.trans qp).ne'
    have n0 : (w.N : ℝ) ≠ 0 := by exact_mod_cast w.N_pos.ne'
    rw [built.fee x hv hm',et,← eq]
    field_simp

end Display
end Action
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
