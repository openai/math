module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shore
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.ReedPen
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.NumberTheory.Langlands.ValuationFraction

/-! # Valuation of the polygon coupon -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.OAI.NumberTheory.Langlands.Witt Peel
namespace FieldOver

open ArithmeticGeometry.Langlands

variable {G : Ground} (F : FieldOver G)

lemma ashore_zero (u : unitBall F.K) (hu : u ≠ 0) (x : F.W) :
    F.ashore (-Real.log ‖u‖) x = 0 ↔ WittVector.teichmuller G.p u ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem,Tags.comap_depth,Tags.integralDepth,neg_div]
  have h : (u : F.K) ≠ 0 := fun e => hu (Subtype.ext e)
  have e := pRad_log G.p (norm_pos_iff.mpr h)
  refine mem_bracket_iff_dvd_of_scaled u e.symm ⟨_,mul_inv_cancel₀ h,?_⟩ x
  change ‖_‖ = _
  rw [norm_inv,pRad_neg,e]

lemma sieve_zero (u : unitBall F.K) (hu : u ≠ 0) (t : Tag G.p F.K) (x : F.W) :
    F.sieve t _ (F.ashore (-Real.log ‖u‖) x) = 0 ↔
      x ∈ Ideal.span {t.α,WittVector.teichmuller G.p u} := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_pair]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨r,e⟩ := (F.ashore_zero u hu (x-t.α*q)).mp (by rw [map_sub,map_mul,h]; exact sub_self _)
    exact ⟨q,r,by rw [mul_comm q,mul_comm r, ←e,add_sub_cancel]⟩

  · rintro ⟨q,r,rfl⟩
    rw [map_add,(F.ashore_zero u hu _).mpr (dvd_mul_left ..),add_zero,map_mul]
    exact dvd_mul_left ..

lemma dvd_iff_nlog {u v : unitBall F.K} (hu : u ≠ 0) (hv : v ≠ 0) :
    u ∣ v ↔ -Real.log ‖u‖ ≤ -Real.log ‖v‖ := by
  rw [neg_le_neg_iff,Real.log_le_log_iff (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hu),
    unitBall.dvd_iff_norm_le]

lemma nlog_between {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ u : unitBall F.K, u ≠ 0 ∧ a < -Real.log ‖u‖ ∧ -Real.log ‖u‖ < b := by
  have hp : 0 < Real.log G.p :=
    Real.log_pos (Nat.one_lt_cast.mpr (Fact.out : G.p.Prime).one_lt)
  obtain ⟨q,l,r⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hp).mpr h)
  have hq : ‖F.scale q‖ ≤ 1 := by
    rw [F.norm_scale, ← pRad_zero G.p, pRad_le_pRad]
    exact (div_nonneg ha hp.le).trans l.le
  refine ⟨⟨_,hq⟩, fun e => F.scale_ne_zero q (congrArg Subtype.val e), ?_⟩
  change a < -Real.log ‖F.scale q‖ ∧ -Real.log ‖F.scale q‖ < b
  rw [F.norm_scale,log_pRad,neg_mul,neg_neg]
  exact ⟨(div_lt_iff₀ hp).mp l,(lt_div_iff₀ hp).mp r⟩

end FieldOver
namespace Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center) {F : FieldOver R.toGround}
  (T : Trait S) (n : ℕ+) {l : ℕ}
  (a : unitBall F.K)
  (C : Scene S F) (x : C.Framed)

def seiche : Ideal (unitBall F.K) :=
  fine (T.eval a c.peg) n (a^(n : ℕ)) (c.chisel x.data)

lemma seiche_scalar :
    a ^ (n : ℕ) ∈ c.seiche T n a C x := scalar_mem _ _ _ (c.chisel x.data)

variable (t : Tag R.p F.K) (h : ∀ i, C.tag i = t) (hat : C.At (T.eval a))

include h hat

lemma seiche_le_iff {u : unitBall F.K} (hu : u ≠ 0) (hs : u ∣ a ^ (n : ℕ)) :
    c.seiche T n a C x ≤ Ideal.span {u} ↔ c.beachTest t (-Real.log ‖u‖) x := by
  have ha : a ∣ T.eval a c.peg := by
    have : Polynomial.X ∣ T.q c.peg :=
      Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact T.vanishes _)
    have d := map_dvd (Polynomial.aeval a) this
    rwa [Polynomial.aeval_X] at d
  have hd : u ∣ T.eval a c.peg ^ R.p ^ (n : ℕ) :=
    hs.trans ((pow_dvd_pow_of_dvd ha (n : ℕ)).trans (pow_dvd_pow _
      (Nat.lt_pow_self (Fact.out : R.p.Prime).one_lt).le))
  have ht : gap (T.eval a c.peg) R.p = t.α := by
    rw [← h c.peg]; exact (hat c.peg).symm
  rw [seiche, fine_le_iff hd hs, raw, Ideal.span_le, Set.insert_subset_iff, ht,
    beachTest, funext_iff,
    Set.range_subset_iff]
  refine (and_iff_right (show t.α ∈ _ from Ideal.subset_span (Or.inl rfl))).trans ?_
  refine forall_congr' fun i => ?_
  rw [← c.map_chisel]
  exact (F.sieve_zero u hu t _).symm

open Classical in
theorem depth_seiche (ha : a ≠ 0) (w : unitBall F.K)
    (hw : c.seiche T n a C x = Ideal.span {w}) :
    c.depth C t h (n * (-Real.log ‖a‖)) x.strings =
      if x.pilot.badge.White then -Real.log ‖w‖ else 0 := by
  have hp : (n : ℝ) * (-Real.log ‖a‖) = -Real.log ‖a ^ (n : ℕ)‖ := by
    rw [norm_pow,Real.log_pow,mul_neg]
  rw [hp]
  have hd : w ∣ a ^ (n : ℕ) :=
    Ideal.mem_span_singleton.mp (hw ▸ c.seiche_scalar T n a C x)
  have hw₀ := ne_zero_of_dvd_ne_zero (pow_ne_zero _ ha) hd
  have hy := (F.dvd_iff_nlog hw₀ (pow_ne_zero _ ha)).mp hd
  have hy₀ : 0 ≤ -Real.log ‖w‖ := neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) w.2)
  apply le_antisymm
  · apply c.depth_le_of
    intro d hd' hx
    by_contra! hg
    have h₀ : 0 < d := lt_of_le_of_lt (by split <;> [exact hy₀; exact le_rfl]) hg
    have hxd := hx.resolve_left h₀.not_ge
    rw [ite_eq_left ((c.tube_iff t h d x h₀).mp hxd).1] at hg
    obtain ⟨u,hu,hwu,hud⟩ := F.nlog_between hy₀ hg
    have hs := (F.dvd_iff_nlog hu (pow_ne_zero _ ha)).mpr (hud.le.trans hd')
    have le := (c.seiche_le_iff T n a C x t h hat hu hs).mpr
      ((c.tube_iff t h _ x (hy₀.trans_lt hwu)).mp (c.tube_anti C t h hud.le hxd)).2
    rw [hw, Ideal.span_singleton_le_span_singleton, F.dvd_iff_nlog hu hw₀] at le
    exact hwu.not_ge le
  · split
    · apply c.le_depth _ _ _ hy
      refine or_iff_not_imp_left.mpr fun hpos => ?_
      rw [c.tube_iff t h _ x (lt_of_not_ge hpos),← c.seiche_le_iff T n a C x t h hat hw₀ hd]
      exact ⟨by assumption,hw.le⟩
    · exact c.depth_nonneg _ _ _ (hy₀.trans hy)

omit h hat
open AG

variable (hl : R.p^(n : ℕ) + 1 ≤ l)

include hl

private lemma pier_digit
    (y : R.Coord F.ring) (hy : core.proj R.p _ y = a)
    (v : R.Jet ⊤ F.ring) :
    core.proj R.p _ (JetRing.nib (c.tau T y) n (JetRing.lower (le_top : (l : ℕ∞) ≤ _) v)) =
      lead (T.eval a c.peg) (R.p^(n : ℕ)) (R.unjet _ v) := by
  have he : (core.proj R.p _).hom.toRingHom (c.tau T y) = T.eval a c.peg :=
    (T.map_eval y (core.proj R.p _).hom _).trans (congrArg (T.eval · c.peg) hy)
  obtain ⟨v,rfl⟩ := JetRing.of_surjective v
  rw [Ground.unjet_of, JetRing.lower_of, JetRing.nib_of _ (by exact_mod_cast hl)]
  exact (map_lead (core.proj R.p F.ring).hom.toRingHom _ v).trans (congrArg (fun t => lead t _ _) he)

lemma pen_seiche (y : (Layer.plain S l).space F.ring)
    (hp : core.proj R.p _ y.1 = a)
    (hy : y.2 = (S.forget le_top).app x.pilot.data) :
    (c.pen T n l).ideal.val y = c.seiche T n a C x := by
  let P := c.pen T n l
  have N : (P.x none).eval y = a^(n : ℕ) :=
    (map_pow (core.proj R.p F.ring).hom (show R.Coord F.ring from y.1) _).trans (congrArg (· ^ (n : ℕ)) hp)
  have E (i) : (P.x (some i)).eval y =
      lead (T.eval a c.peg) (R.p^(n : ℕ)) (c.chisel x.data i) := by
    have h1 : JetRing.lower (le_top : (l : ℕ∞) ≤ _) (c.chisel x.pilot.data i) =
        c.chisel y.2 i := by rw [hy]; exact c.map_chisel _ _ _
    have h2 : R.unjet _ (c.chisel x.pilot.data i) = c.chisel x.data i :=
      (c.map_chisel ..).trans (congrArg (c.chisel · i) x.pilot_full)
    exact (congrArg (fun v => core.proj R.p _ (JetRing.nib (c.tau T y.1) n v)) h1.symm).trans
      ((pier_digit c T n a hl y.1 hp _).trans (congrArg _ h2))
  rw [Wing.Stem.ideal, QIdeal.val_span,seiche,fine]
  refine congrArg Ideal.span (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨(_|i),rfl⟩
    · exact Or.inl N
    exact Or.inr ⟨i,(E i).symm⟩
  · rintro _ (rfl | ⟨i,rfl⟩)
    · exact ⟨none,N⟩
    exact ⟨some i,E i⟩

end Shape.Center
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
