module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Fold
public import OAI.NumberTheory.Langlands.LatticeModifications.TwoTerms

/-! # The two-term recipe -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain Corr.Recipe Op

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)

local notation "fst" => pair.fst p k [x, y] [y, x]
local notation "dr" => width x y false
local notation "hr" => width x y true

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]

namespace Fold
variable {p k x y} (z : Fold p k x y) (t : Bool)

lemma e_killed (h : 0 < hr) :
    (z.half false).post fst (Category.comp_id _) = 0 := by
  apply z.strong.injective (.id _) (Category.id_comp _)
  dsimp only
  rw [thenAs_post _ _ z.pb.proper.rep z.fstProp (.id _) _ _
    (show fst ≫ _ = stem .. from rfl) (show fst ≫ chair .. = stem .. from rfl), z.combine,
    ← thenAsₗ_apply, map_zero]
  refine detect z.pb _ fun i _ => ?_
  rw [integral_post _ z.pb.proper z.fstProp, map_pow, z.pull]
  have u := Tower.skinny z.stem_proper (z.tower false) i 0 (Nat.zero_le _)
  rw [pow_zero, mul_one, ite_eq_right (show 0 ≠ width x y (!false) from h.ne)] at u
  exact u

lemma r_post (h : 0 < hr) :
    (z.half true).post fst (Category.comp_id _) = 1 := by
  have b := z.turn.2.2
  rwa [result, ← postₗ_apply, map_add, postₗ_apply, z.e_killed h, zero_add] at b

section

variable [ChainOrientationLaws p k n E]

lemma join_rel :
    Corr.rel (z.half t) = (ChainOrientation.step x).thenAs (z.tower t).emit rfl := by
  have a : orient p k [x, y] =
      (ChainOrientation.step x).thenAs (seat p k x y) rfl := by
    have b := orient_append p k [x] [y]
    rw [orient_singleton, orient_singleton] at b
    exact b
  rw [Corr.rel, thenAsₗ_apply, a, ← z.combine]
  exact assoc _ _ _ (ChainOrientationLaws.proper x).rep z.pb.proper.rep z.fstProp.rep
    _ _ _ _

lemma term : Term (z.half t) (fromSide y t) t (width x y t) (width x y (!t)+1) := by
  have eq : showWing p k x y t ≫ fst ≫ src .. = inner p k x y t ≫ outer p k x y t ≫ src .. :=
    (congrArg (· ≫ src ..) (route p k x y t)).trans (Category.assoc ..)
  refine ⟨_, _, _, _, _, _, _, _, route .., eq, (z.out t).pb, (z.sub t).pb, wing_iso ..,
    wing_cuts p k x y t, z.showProp t, ?_⟩
  have a := (ChainOrientationLaws.proper (p := p) (k := k) x).rep
  rw [assoc _ _ _ a (z.out t).law.proper.rep (z.sub t).law.proper.rep _ _ rfl (Category.assoc ..),
    ← thenAs_post _ _ a (z.showProp t) z.stem_proper.rep (route ..)
      (show stem p k x y ≫ src .. = fst ≫ src .. from rfl)]
  exact z.join_rel t

lemma payload :
    ∃ α : Op (showWing p k x y t ≫ fst ≫ src ..),
      α.HasDegree (-(wordDim [x,y] : ℤ)) ∧
      (0 < width x y t → α.Strong (-(wordDim [x,y] : ℤ))) ∧
      Corr.rel (z.half t) = α.post (showWing p k x y t) rfl := by
  have e : (inner p k x y t ≫ outer ..) ≫ src .. = showWing p k x y t ≫ fst ≫ src .. :=
    congrArg (· ≫ src ..) (route ..).symm
  have w : -(wordDim [x,y] : ℤ) = -(x.dim : ℤ) +
      ((1 - width x y t) + (1 - ↑(width x y (!t) + 1))) := by
    have := width_sum x y t
    have := y.rank_pos.trans_le y.rank_le
    simp [wordDim,Step.dim,z.rank]
    omega
  rw [w]
  have h := ChainOrientationLaws.strong (p := p) (k := k) x
  refine ⟨_, h.degree.thenAs ((z.out t).degree.thenAs (z.sub t).degree rfl) e,
    fun hp => h.thenAs (((z.out t).strong hp).thenAs ((z.sub t).strong (by omega)) rfl) e,
    ?_⟩
  rw [← thenAs_post _ _ (ChainOrientationLaws.proper x).rep (z.showProp t)
    z.stem_proper.rep (route ..)
      (show stem p k x y ≫ src .. = fst ≫ src .. from rfl)]
  exact z.join_rel t

omit [Finite E] [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  [ChainOrientationLaws p k n E] in
lemma widths (hx : x.rank = 1) (hf : x.factor = y.factor) :
    h x y = hr ∧ n - h x y = dr := by
  have r : h x y = hr := by
    unfold h width share direct
    rw [ite_eq_left hf.symm, hx]
    cases x.down <;> cases y.down <;> rfl
  have : dr + hr = n := width_sum x y false
  omega

lemma splits [Nontrivial (A (chain p k [x]))] (hx : x.rank = 1) (hf : x.factor = y.factor) :
    Splits (z.half true) (z.half false) z.result := by
  obtain ⟨r,d⟩ := widths hx hf
  refine ⟨?_, ?_, z.half_degree _, z.half_degree _, ?_, add_comm ..⟩
  · rw [d, r, show (!y.down) = fromSide y true by unfold fromSide; cases y.down <;> rfl]
    exact z.term true
  · rw [d, r, show y.down = fromSide y false by unfold fromSide; cases y.down <;> rfl]
    exact z.term false
  · intro n2
    have : 0 < hr ∧ 0 < dr := by
      rw [← d, ← r, h]
      split <;> omega
    exact ⟨z.half_ne true this.1, z.half_ne false this.2⟩

lemma recipe [Nontrivial (A (chain p k [x]))] (hx : x.rank = 1) (hf : x.factor = y.factor) :
    Corr.Recipe.Sum z.result := by
  have a := splits z hx hf
  exact ⟨_, _, a.r, a.s, a.rd, a.sd, a.nz, a.add⟩

end

end Fold
end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
