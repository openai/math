module
public import OAI.NumberTheory.RankCircuits.LT.Match.Disjoint
public import OAI.NumberTheory.RankCircuits.LT.Match.Echo
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift

/-! The split-orbit escape argument for amplitudes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Pointwise

section Ratio
variable {R S : Type} [CommRing R] [CommRing S]

private def ratio (g : GL2 R) : R := (traceDet g).1 ^ 2 * ↑(g.det⁻¹)

private lemma ratio_eq (g : GL2 R) {x : R} :
    ratio g = x ↔ (traceDet g).1 ^ 2 = x * (traceDet g).2 := by
  rw [ratio]
  change _ ↔ _ = x * ↑g.det
  rw [Units.mul_inv_eq_iff_eq_mul]

@[fun_prop]
private lemma continuous_ratio [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (ratio (R := R)) := by
  unfold ratio
  refine Continuous.mul (by fun_prop) ?_
  exact Units.continuous_val.comp GL2.continuous_det.inv

private lemma ratio_map (f : R →+* S) (g : GL2 R) :
    f (ratio g) = ratio (GL2.map f g) := by
  symm
  rw [ratio_eq, traceDet_map]
  simpa only [Prod.map_fst, Prod.map_snd, map_pow, map_mul] using congrArg f ((ratio_eq g).mp rfl)

private lemma ratio_scalar (z : Rˣ) (g : GL2 R) :
    ratio (GL2.scalar z * g) = ratio g := by
  rw [ratio_eq, traceDet_scalar]
  simp only [mul_pow]
  rw [(ratio_eq g).mp rfl, mul_left_comm]

end Ratio

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

structure Prism (v : Place K) (w : Place E) (p : GL2 (Ade K) → GL2 (Ade E)) : Prop where
  continuous : Continuous p
  scalar (z : (Ade K)ˣ) (g) : ∃ y, p (GL2.scalar z * g) = GL2.scalar y * p g
  here {x} : Rooted {v} x → Rooted {w} (p x)
  away {y} : Rooted ({v}ᶜ) y → Rooted ({w}ᶜ) (p y)
  join {x y} : Rooted {v} x → Rooted ({v}ᶜ) y → p (x*y) = p x * p y

/-- Within a compact on which P holds. -/
def Held {G : Type*} [TopologicalSpace G] (A : Amp G) (P : G → Prop) : Prop :=
  ∃ s, IsCompact s ∧ A.Within s ∧ ∀ g ∈ s, P g

variable (v : Place K) (w : Place E)
  (cast : GL2 (Ade K) → Ade E × Ade E)

/-- No split ratio. -/
def Dark (g : GL2 (Ade K)) : Prop :=
  ∀ x : E, (cast g).1 ^ 2 ≠ Ade.diag (x+x⁻¹+2) * (cast g).2

def Spiky (R : ℝ) (g : GL2 (Ade K)) : Prop :=
  Rooted {v} g ∧ R * ‖w.read (cast g).2‖ ≤ ‖w.read (cast g).1‖ ^ 2

lemma spiky_closed (hc : Continuous cast) (R : ℝ) :
    IsClosed {g | Spiky v w cast R g} := by
  simp only [Spiky, Set.ofPred_and]
  exact (Rooted.closed _).inter (isClosed_le (by fun_prop) (by fun_prop))

variable {v w}

private lemma spike (w : Place E) (g : GL2 (Ade E)) {R : ℝ}
    (h : R * ‖w.read (traceDet g).2‖ ≤ ‖w.read (traceDet g).1‖ ^ 2) :
    R ≤ ‖w.read (ratio g)‖ := by
  have pos : 0 < ‖w.read (traceDet g).2‖ := by
    apply norm_pos_iff.mpr
    exact (g.det.isUnit.map w.read).ne_zero
  apply le_of_mul_le_mul_right _ pos
  rwa [← norm_mul, ← map_mul, ← (ratio_eq g).mp rfl, map_pow, norm_pow]

/-- For a fixed control away from the escape spot, any sufficiently spiky factor
there produces a dark product, even with arbitrary scalar convolution. -/
theorem Prism.escape (h : EchoFloor E)
    {p : GL2 (Ade K) → GL2 (Ade E)} (hp : Prism v w p)
    {M : Amp (GL2 (Ade K))} (hm : Held M (Rooted {v}ᶜ)) :
    ∃ B, ∀ R, B < R → ∀ I : Amp (GL2 (Ade K)),
      Held I (Spiky v w (traceDet ∘ p) R) → ∀ Z : Amp ((Ade K)ˣ),
        Held (I*M*Z.push GL2.scalar) (Dark (traceDet ∘ p)) := by
  obtain ⟨s,hs,ms,gms⟩ := hm
  obtain ⟨B,hB⟩ := echo h w (hs.image (continuous_ratio.comp hp.continuous))
  refine ⟨B, ?_⟩
  rintro R hR I ⟨t,ht,it,git⟩ Z
  obtain ⟨u,hu,zu⟩ := Z.exists_within
  refine ⟨_, (ht.mul hs).mul (hu.image GL2.continuous_scalar),
    (it.mul ms).mul (zu.push _), ?_⟩
  rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,_,⟨z,_,rfl⟩,rfl⟩ a hsplit
  obtain ⟨hx,large⟩ := git x hx
  simp only [Function.comp_apply] at hsplit
  rw [← (GL2.scalar_commute _ _).eq] at hsplit
  obtain ⟨z',e⟩ := hp.scalar z (x*y)
  have split := (ratio_eq _).mpr hsplit
  rw [e, ratio_scalar, hp.join hx (gms y hy)] at split
  refine hB _ (ratio (p y)) ⟨y,hy,rfl⟩ ?_ ?_ a split
  · intro i hi
    rw [ratio_map, ratio_map, map_mul, hp.here hx i hi, one_mul]
  · rw [ratio_map, map_mul, hp.away (gms y hy) w (by simp), mul_one, ← ratio_map]
    exact hR.trans_le (spike w (p x) large)

variable (t : Flight K E) {r : Row} {v : Spot K r} {w : Spot E r}
  (e : w.under t.i = v) (hs : ¬ t.Split v)
include e hs

lemma one_above :
    Place.under t.i ⁻¹' {v.place} = {w.place} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ?_)
  · rintro ⟨s,u⟩ h
    change (u.under t.i).place = v.place at h
    have : s = r := congrArg Place.row h
    subst s
    have : u.under t.i = v := by cases h; rfl
    rw [t.nonsplit_unique e hs this]
    rfl
  · change (w.under t.i).place = v.place
    rw [e]

lemma prism_down :
    Prism v.place w.place (GL2.map (Ade.map t.i)) where
  continuous := by fun_prop
  scalar z g := by rw [map_mul, GL2.map_scalar]; exact ⟨_,rfl⟩
  here hx := (hx.map _).mono (one_above t e hs).le
  away hy := (hy.map _).mono (Set.compl_subset_compl.mpr (one_above t e hs).ge)
  join _ _ := map_mul _ _ _

lemma prism_up :
    Prism w.place w.place (bfold (GL2.map (Ade.map t.job)) t.d) where
  continuous := by fun_prop
  scalar z g := ⟨_,bfold_scalar_mul _ _ z g⟩
  here hx := by rw [← one_above t e hs] at *; exact hx.flight_fold _
  away hy := by
    rw [← one_above t e hs, ← Set.preimage_compl] at *
    exact hy.flight_fold _
  join hx hy := by
    rw [← one_above t e hs] at hx hy
    rw [← Set.preimage_compl] at hy
    exact hx.flight_fold_mul hy disjoint_compl_right _

end OAI.NumberTheory.RankCircuits.LT.Match
