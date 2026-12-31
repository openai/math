module

public import OAI.NumberTheory.Langlands.LatticeModifications.MoveSeed
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.GaugeNear

/-!
# Two error ideals; transport across a Laurent gauge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable (p : Nat.Primes)
abbrev WL := Laurent p (unitBall (K₀ p))

/-- Witt digit error modulo a precise depth. -/
def dust (d : ℝ) (n : ℕ) : Ideal (WI p) :=
  iDep p d ⊔ Ideal.span {(p.val : WI p)^n}

lemma le_dust (d n) : iDep p d ≤ dust p d n := le_sup_left

variable {p} {d : ℝ} {n : ℕ}

lemma mem_dust {x : WI p} :
    x ∈ dust p d n ↔ ∃ y, x - (p.val : WI p)^n * y ∈ iDep p d := by
  rw [dust,Submodule.mem_sup]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨y,by simpa⟩
  · rintro ⟨y,h⟩
    exact ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨y,rfl⟩,sub_add_cancel ..⟩

variable {m : ℕ} {E : Type}

local notation "π" => algebraMap (WI p) (WR p)

/-- Through d, x and y differ on right by a gauge 1 + O(p^b). -/
def Haze (d : ℝ) (b : ℤ) (x y : Gauge m E (WR p)) : Prop :=
  ∃ g : Gauge m E (WL p), g.Near b ∧ Congr (dep p d) (x * map Frame.of g) y

lemma of_laurent (x : Gauge m E (WI p)) : map Frame.of (laurent x) = map π x := rfl

namespace Haze

variable {b : ℤ} {x y z w : Gauge m E (WR p)}

lemma weaken (h : Haze d b x y) {b'} (le : b' ≤ b) : Haze d b' x y := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨g,hg.weaken le,h⟩

lemma close (h : Haze d b x y) (hb : 0 < b) :
    Coset.Close (dep p d) (Coset.mk (WI p) x) (Coset.mk (WI p) y) := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨w,rfl⟩ := bounded_zero_iff.mp (hg.bounded hb)
  rw [of_laurent] at h
  exact Coset.close_mk.mpr ⟨w,h⟩

lemma left (h : Haze d b x y) (hc : Congr (dep p d) z w) : Haze d b (z*x) (w*y) := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨g,hg, by rw [mul_assoc]; exact hc.mul h⟩

lemma adjust (h : Haze d b x y) (hx : Congr (dep p d) z x) (hy : Congr (dep p d) y w) :
    Haze d b z w := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨g,hg,(hx.mul (.refl ..)).trans (h.trans hy)⟩

lemma right (h : Haze d b x y) {a : Gauge m E (WL p)} {j} (ha : a.Bounded j)
    (hc : Congr (dep p d) z (map Frame.of a)) : Haze d (b-2*j) (x*z) (y*z) := by
  suffices Haze d (b-2*j) (x * map Frame.of a) (y * map Frame.of a) from
    this.adjust ((Congr.refl ..).mul hc) ((Congr.refl ..).mul hc.symm)
  obtain ⟨g,hg,h⟩ := h
  refine ⟨_,hg.conj ha,?_⟩
  rw [map_mul,map_mul,map_inv,← mul_assoc,← mul_assoc,mul_inv_cancel_right]
  exact h.mul (.refl ..)

lemma trans (h : Haze d b x y) (k : Haze d b y z) (hb : 0 < b) :
    Haze d b x z := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨j,hj,k⟩ := k
  refine ⟨g*j,?_,?_⟩
  · have := MatFamily.Fil.mul hg (hj.bounded hb).1
    rw [neg_zero,add_zero,sub_mul,one_mul] at this
    rw [Near,map_mul]
    exact this.trans hj
  · rw [map_mul,← mul_assoc]
    exact (h.mul (.refl ..)).trans k

private lemma split {x y : WI p} (h : x-y ∈ dust p d n) :
    ∃ z : WL p, (z - Laurent.of y).Fil n ∧ Frame.of z - π x ∈ dep p d := by
  obtain ⟨t,ht⟩ := mem_dust.mp h
  let a := (p.val : WI p)^n * t
  refine ⟨Laurent.of (a + y),?_,?_⟩
  · rw [map_add,add_sub_cancel_right]
    exact Laurent.fil_iff.mpr ⟨t,by simp only [a,map_mul,map_pow,map_natCast,Laurent.pz_natCast]⟩
  change π (a + y) - π x ∈ _
  rw [← map_sub,show a + y - x = -(x-y-a) by abel, map_neg]
  rw [iDep,← Tags.comap_depth,Ideal.mem_comap] at ht
  exact neg_mem (show π (x-y-a) ∈ dep p d from ht)

private lemma splitGauge {u : Gauge m E (WI p)}
    (h : Congr (dust p d n) u 1) (hn : 0 < n) :
    ∃ g : Gauge m E (WL p), g.Near n ∧
      Congr (dep p d) (map Frame.of g) (map π u) := by
  choose a h1 h2 using fun e i j => split (congr_iff.mp h e i j)
  let X : MatFamily m E (WL p) := fun e => Matrix.of (a e)
  have hX : (X-1).Fil n := by
    rw [← map_one (matrix),← map_one laurent,matrix_laurent]
    exact h1
  obtain ⟨g,he,_⟩ := of_near (hX.weaken (by omega))
  refine ⟨g,by rwa [Near,he],?_⟩
  rw [congr_iff,matrix_map,matrix_map,he]
  exact h2

lemma integral {u v : Gauge m E (WI p)}
    (h : Congr (dust p d n) u v) (hn : 0 < n) :
    Haze d n (map π u) (map π v) := by
  have e : Congr (dust p d n) (u⁻¹*v) 1 := by
    simpa using (Congr.refl _ u⁻¹).mul h.symm
  obtain ⟨g,hg,k⟩ := splitGauge e hn
  exact ⟨g,hg,by simpa only [← map_mul,mul_inv_cancel_left] using (Congr.refl _ (map π u)).mul k⟩

lemma mul_integral {u v : Gauge m E (WI p)} (h : Haze d b x y)
    (c : Congr (dust p d n) u v) (hb : 0 < b) (le : b ≤ n) :
    Haze d b (x*map π u) (y*map π v) := by
  have := h.right (bounded_laurent u) (.refl ..)
  rw [of_laurent,mul_zero,sub_zero] at this
  exact this.trans (((integral c (by omega)).weaken le).left (.refl ..)) hb

end Haze

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {l : S.Scope p} {a : l.Rig}

lemma Haze.hop (z : S.Timbre p) {t : a.Zone → ℝ} (rt : Rhythm p.val t) (i)
    {x y : S.MG (WR p)} {b} (h : Haze (t (.inl (!i))) b x y) :
    Haze (t (.inl i)) b (a.hopF (a.tags z) i x) (a.hopF (a.tags z) i y) := by
  obtain ⟨g,hg,e⟩ := h
  have e' := rt.hop (a.depthOK z) rfl i e
  rw [map_mul] at e'
  cases i
  · exact ⟨g,hg,e'⟩
  · refine ⟨F l.perm g,?_,?_⟩
    · rw [Near,matrix_F,← map_one (MatFamily.F _),← map_sub,MatFamily.fil_F]
      exact hg
    · have : a.hopF (a.tags z) true (map Frame.of g) = map Frame.of (F l.perm g) := by
        apply matrix_injective
        funext e; ext i j; exact Frame.frob_of _
      rwa [this] at e'

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
