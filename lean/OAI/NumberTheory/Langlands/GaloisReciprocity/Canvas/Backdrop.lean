module
import OAI.NumberTheory.Langlands.PNT.Operations

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Rhythm
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Session
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev

/-!
# Backdrops and the mask-surviving district
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open MeasureTheory.Langlands

open Angular Tiles FundamentalCurve LieQuotient Real _root_.Filter

variable {B : Base} {Ω : Tower B}
  {S : Song Ω.K} {q : LieQuotient Ω.K} {h : Nat.Primes → Ω.K}
  {c : Backdrop Ω}

def mirror (c : Backdrop Ω) : Mirror Ω.K c.sky where
  proj := c.q.proj
  surj := c.q.proj_surjective

lemma close_iff (hf : q ≤ c.q) (x y : TimeGroup Ω.K) (r : ℝ) :
    near q r x y ↔ TimeGroup.map (projOfLE hf)
      (((mirror c).down x)⁻¹ * (mirror c).down y) ∈ TimeGroup.expBox r := by
  rw [← map_inv, ← map_mul]
  have e (w : TimeGroup Ω.K) : TimeGroup.map (projOfLE hf) ((mirror c).down w) =
      TimeGroup.map q.proj w := Prod.ext rfl (projOfLE_proj hf _)
  rw [e]; rfl

open _root_.MeasureTheory

lemma district (hq : artin Ω.K S.border ≤ c.q) :
    ∃ D : District c.sky, (mirror c).Masked S D ∧ D.factor = 2 := by
  let D : Subgroup c.sky.G := (toArtin hq).ker
  have hc : IsClopen (D : Set c.sky.G) :=
    (isClopen_discrete ({1} : Set S.border.G)).preimage (toArtin hq).continuous
  have hm (x : Ω.K) : c.q.proj x ∈ D ↔ x ∈ S.H := by
    change toArtin hq _ = 1 ↔ _
    rw [toArtin_proj, S.mem_border]
  refine ⟨⟨D, ?_, hc, 2, by norm_num, le_rfl, ?_⟩, hm, rfl⟩
  · exact MonoidHom.normal_ker _
  · obtain ⟨k, hk⟩ : ∃ k, k ∉ S.H := by
      by_contra! hall
      have he : S.H = ⊤ := top_unique (fun x _ => hall x)
      have := S.index
      rw [he, Subgroup.index_top] at this; omega
    have eq : (D : Set c.sky.G)ᶜ = ((c.q.proj k : c.sky.G) * ·) ⁻¹' D := by
      ext x
      obtain ⟨x, rfl⟩ := c.q.proj_surjective x
      change c.q.proj x ∉ D ↔ c.q.proj k * c.q.proj x ∈ D
      rw [← map_mul, hm, hm, Subgroup.mul_mem_iff_of_index_two S.index]
      tauto
    have ht := measureReal_compl (μ := haarProb c.sky.G) hc.1.measurableSet
    rw [eq, probReal_univ, measureReal_def] at ht
    erw [measure_preimage_mul (haarProb c.sky.G) (c.q.proj k) D, ← measureReal_def] at ht
    linarith

variable [B.Valid] [Ω.Valid] [HaveScene]

structure Center (S : Song Ω.K) (q : LieQuotient Ω.K) (h : Nat.Primes → Ω.K)
    (c : Backdrop Ω) : Prop where
  heard : Heard S q
  fine : q ≤ c.q
  primes : c.good = good q
  beats (p) : c.frob p = c.q.proj (h p)
  genuine : c.Genuine

lemma center (hq : Heard S q) (hd : Drums h)
    (r : LieQuotient Ω.K) (hf : q ≤ r) (hs : ∀ p, good q p → r.Good p) :
    ∃ c, Center S q h c ∧ c.q = r := by
  refine ⟨⟨r, good q, fun p => r.proj (h p), Ω.restored r⟩, ⟨hq, hf, rfl, fun p => ?_, ?_⟩, rfl⟩
  · rfl
  · exact HaveScene.genuine_of _ rfl (good_many q) hs (fun p hp => hd.stage (hs p hp))

namespace Center

variable (cen : Center S q h c)
include cen

lemma reflects : (mirror c).Reflects S h := by
  refine ⟨fun C x => congrArg _ (cen.heard.coord C ?_), fun _ => cen.beats _⟩
  simpa only [projOfLE_proj] using! congrArg (projOfLE cen.fine)
    (show c.q.proj _ = c.q.proj x from (mirror c).proj_label _)

lemma field : artin Ω.K S.border ≤ c.q :=
  cen.heard.border.trans cen.fine

lemma border_test (v : FinPlace S.border) (hp : good q v.p) :
    v.arFrob ℚ = 1 ↔ h v.p ∈ S.H := by
  have := cen.genuine
  have he := c.isConj_arFrob cen.field v (by rw [cen.primes]; exact hp)
  rw [cen.beats, toArtin_proj] at he
  rw [← S.mem_border]
  exact ⟨fun h => isConj_one_right.mp ((isConj_one_right.mpr h).trans he.symm),
    fun h => isConj_one_right.mp ((isConj_one_right.mpr h).trans he)⟩

end Center

open PNT

def split (S : Song Ω.K) (q : LieQuotient Ω.K) (h : Nat.Primes → Ω.K) : Nat.Primes → ℝ :=
  {p | good q p ∧ h p ∈ S.H}.indicator (fun _ => 1)

lemma split_pnt (hc : ChebotarevLaw .sharp)
    (hq : Heard S q) (hd : Drums h) :
    ∃ pnt, Sharp PNT.primes (split S q h) 2⁻¹ pnt := by
  classical
  obtain ⟨c, cen, -⟩ := center hq hd q le_rfl (fun p hp => hp.1)
  have hf : {p | ¬ good q p}.Finite := good_many q
  have hm : ElementModel hf.toFinset (1 : Gal(S.border/ℚ))
      (fun v : FinPlace ℚ => split S q h v.p) := by
    refine ⟨fun v => by unfold split Set.indicator; split <;> simp,
            fun v => by unfold split Set.indicator; split <;> simp,
            fun v _ _ hp => ?_⟩
    have hp : good q v.p := not_not.mp (mt hf.mem_toFinset.mpr hp)
    let f := algebraMap ℚ S.border
    have hn : (v.over f).Nonempty := by
      obtain ⟨u, hu⟩ := FinPlace.restrict_surjective f v
      exact ⟨u, (u.mem_over ..).mpr hu⟩
    rw [elementWeight, eq_div_iff (by exact_mod_cast (Finset.card_pos.mpr hn).ne'),
      mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have he : u.p = v.p := by rw [← u.p_restrict f, (u.mem_over ..).mp hu]
    have ht := cen.border_test u (by rw [he]; exact hp)
    rw [he] at ht
    simp [split, Set.indicator, hp, ht]
  obtain ⟨pnt, -, he⟩ := hasSharpPNT_iff.mp (hc.model hm)
  rw [show Module.finrank ℚ S.border = 2 from S.d_border, Nat.cast_ofNat] at he
  refine ⟨pnt, Sharp.of_theta_eq he (fun x => ?_)⟩
  symm
  refine Finset.sum_equiv FinPlace.ratEquiv (fun v => ?_) (fun v _ => ?_)
  · simp [ideals]
  · simp [Size.L, ideals]

lemma Center.district (cen : Center S q h c) {pnt}
    (hp : Sharp PNT.primes (split S q h) 2⁻¹ pnt) :
    ∃ D, (mirror c).Masked S D ∧ Band.PrimeLaw pnt D := by
  obtain ⟨D, hm, he⟩ := Canvas.district cen.field
  refine ⟨D, hm, ?_⟩
  rw [Band.PrimeLaw, he]
  have e : {p | c.sky.good p ∧ c.sky.frob p ∈ D.H} =
      {p | good q p ∧ h p ∈ S.H} := by
    ext p; change c.good p ∧ c.frob p ∈ D.H ↔ _
    rw [cen.primes, cen.beats]
    exact and_congr_right (fun _ => hm _)
  rw [e]
  exact hp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
