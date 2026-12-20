module

public import OAI.NumberTheory.RankCircuits.W.Mesh
public import OAI.NumberTheory.RankCircuits.W.Depth

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Set
open scoped Pointwise

variable {p : Nat.Primes} {S : Scene}

namespace Spectrum.Model
open W

variable {M : Model S (Cp p)} {F : Frame S} {U V : Set F.M}
  {k : ℕ} {h g d : ℝ} {x y : W p M.A}

lemma deep_e (F : Frame S) (U : Set F.M) (hx : Deep k h x) :
    Deep k h (M.wact.e F U x) :=
  hx.apply (M.wact.e F U).toAddMonoidHom fun _ _ => by
    rw [← M.algebraMap_apply, ← Algebra.smul_def, ← Algebra.smul_def]
    exact (M.wact.e F U).map_smul _ _


/-- Global slope filtration, including a forward support condition. -/
structure Slope (M : Model S (Cp p)) (F : Frame S) (k : ℕ) (d h : ℝ)
    (x : W p M.A) : Prop where
  forward : M.wact.Forward F x
  deep : ∀ (U : Set F.M), IsCell U → HBd U →
    ∀ b, (∀ q ∈ U, b ≤ h + q.fst*d) → Deep k b (M.wact.e F U x)

lemma Slope.shorten (hx : M.Slope F k d h x) {n} (hn : n ≤ k) :
    M.Slope F n d h x :=
  ⟨hx.forward,fun _ hu hb _ ht => (hx.deep _ hu hb _ ht).shorten hn⟩

lemma Slope.project (hx : M.Slope F k d h x) (hu : IsCell U) :
    M.Slope F k d h (M.wact.e F U x) := by
  refine ⟨hx.forward.project hu, ?_⟩
  intro V hv hb b ht
  rw [M.wact.inter F hv hu]
  exact hx.deep _ (hv.inter hu) (hb.mono inter_subset_left) b (fun q h => ht q h.1)

lemma clears_slope (hu : IsCell U) (hpos : PosBand U) :
    M.Clears F U k h d x ↔ M.Slope F k d h (M.wact.e F U x) := by
  constructor
  · intro hx
    refine ⟨Action.forward_pos hu hpos (M.wact.idempotent F hu _), ?_⟩
    intro V hv _ b ht
    rw [M.wact.inter F hv hu]
    exact hx _ (hv.inter hu) inter_subset_right b (fun q h => ht q h.1)
  · intro hx V hv sub b ht
    rw [← M.wact.e_subset F hv hu sub]
    exact hx.deep _ hv (hpos.hBd.mono sub) b ht


lemma slope_empty (hx : M.wact.Forward F x) : M.Slope F 0 d h x :=
  ⟨hx,fun _ _ _ _ _ => deep_empty⟩

lemma slope_zero : M.Slope F k d h 0 :=
  ⟨fun _ _ => map_zero _, fun _ _ _ _ _ => by simp⟩

lemma slope_scalar (r : Ainf p) :
    M.Slope F k d 0 (scalar M.A r) := by
  rw [← M.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro a ha
    rw [map_smul,M.wact.one F (F.above_cell ha.ne) ha]
  · intro U hu _ b ht
    by_cases hz : 0 ∈ U
    · exact deep_nonpos (by simpa using ht 0 hz)
    rw [map_smul,M.wact.one_zero F hu hz,smul_zero]
    exact deep_zero

lemma Slope.add (hx : M.Slope F k d h x) (hy : M.Slope F k d h y) :
    M.Slope F k d h (x+y) :=
  ⟨hx.forward.add hy.forward,fun _ hu hb _ ht => by
    rw [map_add]
    exact (hx.deep _ hu hb _ ht).add (hy.deep _ hu hb _ ht)⟩

lemma Slope.mul (hx : M.Slope F k d h x) (hy : M.Slope F k d g y) :
    M.Slope F k d (h+g) (x*y) := by
  refine ⟨hx.forward.mul hy.forward,?_⟩
  intro U hu hb b ht
  apply deep_of_lt
  intro c hc
  let t := (b-c)/3
  obtain ⟨ε,hε,he⟩ := mul_cont d (show 0 < t by dsimp [t]; linarith)
  refine M.wact.mesh_mul F hx.forward hy.forward hu hb hε (Deep k c)
    deep_zero (fun _ _ => Deep.add) ?_
  rintro V W hV hW bV bW i j hi hj ⟨q,hq,hq'⟩
  have dx := hx.deep _ hV bV (h+i*d-t) (fun r hr => by
    linarith [abs_lt.mp (he _ _ (hi r hr))])
  have dy := hy.deep _ hW bW (g+j*d-t) (fun r hr => by
    linarith [abs_lt.mp (he _ _ (hj r hr))])
  refine deep_e F U ((dx.mul dy).mono ?_)
  linarith [abs_lt.mp (he _ _ hq'),ht q hq, show t = (b-c)/3 from rfl]

lemma Slope.phi (hx : M.Slope F k d h x) (j : ℤ) :
    M.Slope F k d ((p.val:ℝ)^j*h) (W.phi j x) := by
  let t := (p.val:ℝ)^j
  have ht : 0 < t := scale_pos p j
  constructor
  · intro a ha
    have h : F.above a = t • F.above (a/t) := by
      ext q
      obtain ⟨r,rfl⟩ : ∃ r, t • r = q := ⟨t⁻¹ • q,smul_inv_smul₀ ht.ne' _⟩
      rw [smul_mem_smul_set_iff₀ ht.ne']
      exact (div_lt_iff₀' ht).symm
    have h' := div_neg_of_neg_of_pos ha ht
    rw [h,← M.phi_e F (F.above_cell h'.ne),hx.forward _ h']
  · intro U hu hb b g
    let V := t⁻¹ • U
    have hV : IsCell V := hu.smul (inv_pos.mpr ht)
    have eq : t • V = U := smul_inv_smul₀ ht.ne' _

    rw [← eq, ← M.phi_e F hV, ← mul_div_cancel₀ b ht.ne']

    apply (deep_phi j).mpr
    apply hx.deep _ hV (hb.smul (inv_pos.mpr ht))
    intro q hq
    rw [div_le_iff₀' ht,mul_add,← mul_assoc]
    exact g (t • q) (eq ▸ smul_mem_smul_set hq)

lemma slope_filtered (M : Model S (Cp p)) (F : Frame S) (k : ℕ) (d : ℝ) :
    Filtered (M.Slope F k d) :=
  ⟨fun _ => slope_zero, fun n => by simpa using slope_scalar (M:=M) (F:=F) (k:=k) (d:=d) n,
    Slope.add,Slope.mul,fun j hx => hx.phi j⟩

/-- Commutator correction is small at unchanged digit count. -/
lemma Slope.error (hx : M.Slope F k d h x) (hu : IsCell U) :
    M.Slope F k d h (D (M.wact.e F U x) - M.wact.e F U (D x)) := by
  induction hu with
  | univ => simpa [M.wact.univ] using (slope_zero (M:=M) (F:=F) (k:=k) (d:=d) (h:=h))
  | empty =>
    rw [M.wact.empty,M.wact.empty,D_zero,sub_self]
    exact slope_zero
  | @cut U hu z a hz ha ih =>
    have c : IsCut U z a := ⟨hu,hz,ha⟩
    have s := (slope_filtered ..).error_add (hx.project c.left) (hx.project c.flip.left)
    rw [M.wact.cut F c] at s
    have t := s.add ih
    rw [sub_add_sub_cancel] at t
    have u := t.project c.left
    rw [map_sub,map_add,M.wact.e_subset F c.left hu inter_subset_left] at u

    have dy := M.D_support F c.left (M.wact.idempotent F c.left x)
    have dz := M.D_support F c.flip.left (M.wact.idempotent F c.flip.left x)
    have disj : Disjoint (U ∩ half z a) (U ∩ half (-z) (-a)) := by
      apply disjoint_left.mpr
      rintro q ⟨_,hq⟩ ⟨_,g⟩
      rw [mem_half,inner_neg_left,neg_lt_neg_iff] at g
      exact g.not_gt hq
    rwa [dy,M.wact.disjoint_range F c.left c.flip.left disj dz,add_zero] at u

lemma Slope.error_deep (hx : M.Slope F k d h x) (hu : IsCell U) (hb : HBd U)
    (b : ℝ) (ht : ∀ q ∈ U, b ≤ h + q.fst*d) :
    Deep k b (D (M.wact.e F U x) - M.wact.e F U (D x)) := by
  have s := (hx.error hu).deep U hu hb b ht
  rwa [map_sub,M.wact.idempotent F hu,M.D_support F hu (M.wact.idempotent F hu x)] at s

lemma Slope.D (hx : M.Slope F (k+1) d h x) : M.Slope F k d h (W.D x) := by
  constructor
  · intro a ha
    exact M.D_support F (F.above_cell ha.ne) (hx.forward _ ha)
  · intro U hu hb b ht
    have s := (hx.shorten k.le_succ).error_deep hu hb b ht
    simpa using (deep_succ.mp (hx.deep _ hu hb b ht)).2.sub s


lemma slope_succ :
    M.Slope F (k+1) d h x ↔ M.Slope F 1 d h x ∧ M.Slope F k d h (D x) := by
  refine ⟨fun hx => ⟨hx.shorten (by omega),hx.D⟩,?_⟩
  rintro ⟨hx,hy⟩
  induction k with
  | zero => exact hx
  | succ k ih =>
    refine ⟨hx.forward,?_⟩
    intro U hu hb b ht
    refine deep_succ.mpr ⟨(deep_succ.mp (hx.deep _ hu hb b ht)).1, ?_⟩
    have s := (ih (hy.shorten k.le_succ)).error_deep hu hb b ht
    simpa using s.add (hy.deep _ hu hb b ht)

lemma slope_iff (hf : M.wact.Forward F x) :
    M.Slope F k d h x ↔ ∀ i < k, M.Slope F 1 d h (D^[i] x) := by
  induction k generalizing x with
  | zero => simp [slope_empty hf]
  | succ k ih =>
    rw [slope_succ, ih (fun a ha => M.D_support F (F.above_cell ha.ne) (hf a ha))]
    constructor
    · rintro ⟨hx,hy⟩ (_|i) hi
      · exact hx
      · exact hy i (by omega)
    · exact fun h => ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

lemma clears_iff (hu : IsCell U) (hpos : PosBand U) :
    M.Clears F U k h d x ↔
      ∀ i < k, M.Clears F U 1 h d (D^[i] (M.wact.e F U x)) := by
  simp only [clears_slope hu hpos]

  have s (i : ℕ) :
      M.wact.e F U (D^[i] (M.wact.e F U x)) = D^[i] (M.wact.e F U x) := by
    induction i with
    | zero => exact M.wact.idempotent F hu x
    | succ i ih => rw [Function.iterate_succ_apply']; exact M.D_support F hu ih
  simp only [s]
  exact slope_iff (Action.forward_pos hu hpos (M.wact.idempotent F hu x))

lemma clears_of_deep (hu : IsCell U) (hx : Deep k g (M.wact.e F U x))
    (ht : ∀ q ∈ U, h + q.fst*d ≤ g) :
    M.Clears F U k h d x := by
  intro V hv sub b hb
  rcases V.eq_empty_or_nonempty with e|⟨q,hq⟩
  · rw [e,M.wact.empty]
    exact deep_zero
  rw [← M.wact.e_subset F hv hu sub]
  exact (deep_e F V hx).mono ((hb q hq).trans (ht q (sub hq)))

end Spectrum.Model

namespace Spectrum.World

variable {α : Type} {w : World S p α} {l : WLabel S} {f g : α → Ainf p} {h d : ℝ}

lemma hit_of_deep {b : ℝ} (hf : W.Deep l.k b (w.proj l.F l.U f))
    (ht : ∀ q ∈ l.U, h + q.fst*d ≤ b) :
    w.Hit l h d f := Model.clears_of_deep l.cell hf ht


lemma Hit.sub (hf : w.Hit l h d f) (hg : w.Hit l h d g) : w.Hit l h d (f-g) := by
  intro V hv sub b hb
  rw [map_sub,map_sub]
  exact (hf V hv sub b hb).sub (hg V hv sub b hb)

lemma Hit.add (hf : w.Hit l h d f) (hg : w.Hit l h d g) : w.Hit l h d (f+g) := by
  intro V hv sub b hb
  rw [map_add,map_add]
  exact (hf V hv sub b hb).add (hg V hv sub b hb)

lemma Hit.lower (hf : w.Hit l h d f) {k : ℕ} {h' d' : ℝ} (hk : k ≤ l.k)
    (ht : ∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) :
    w.Hit {l with k} h' d' f :=
  fun V hv sub b hb => (hf V hv sub b (fun q h => (hb q h).trans (ht q (sub h)))).shorten hk

lemma QuietThrough.hit (hf : w.QuietThrough f l.k) :
    ∃ d > 0, w.Hit l 0 d f := by
  obtain ⟨h,hh,g⟩ := hf _ _ l.cell l.pos
  obtain ⟨_,b,_,hb⟩ := l.pos
  have hp : 0 < max 1 b := lt_of_lt_of_le one_pos (le_max_left ..)
  refine ⟨h / max 1 b,by positivity, hit_of_deep g (fun q hq => ?_)⟩
  rw [zero_add]
  exact (mul_le_mul_of_nonneg_right ((hb hq).2.le.trans (le_max_right ..))
    (by positivity)).trans (mul_div_cancel₀ _ hp.ne').le

end Spectrum.World
end OAI.NumberTheory.RankCircuits
