module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Transfer
import OAI.NumberTheory.ShaAV.Seed.Ram.Gauss

/-!
# A criterion for bounded different

We apply it later to the point given by subtracting a root from the local center.
In addition to separating the inertia conjugates, it suffices to separate
an entire annulus from our point, using tests multilinear in frames of
translates of multiples by integers. Indeed, if the different were too
large, `exists_continuation` would give approximate continuation in the
valuation ring with displacement in a specified range. Applying
`transfer` gives a corresponding displacement on X. Then a separating
test would violate polynomial compatibility of the approximate continuation.
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

section Ring

variable (w : World) [Mist.Ultra w.v] {δ : ℝ}

/-- Thicken a relation at scale δ in the second coordinate (on integral elements). -/
private def thick (R : Subring (ℂ × ℂ)) (hδ : 0 ≤ δ) : Subring (ℂ × ℂ) where
  carrier := {v | w.v v.2 ≤ 1 ∧ ∃ z, (v.1, z) ∈ R ∧ w.v z ≤ 1 ∧ w.v (v.2 - z) ≤ δ}
  zero_mem' := ⟨by simp, 0, R.zero_mem, by simp, by simpa⟩
  one_mem' := ⟨by simp, 1, R.one_mem, by simp, by simpa⟩
  add_mem' := by
    rintro v u ⟨hv,z,hz,hz',h⟩ ⟨hu,t,ht,ht',k⟩
    refine ⟨?_, z+t, R.add_mem hz ht, by mist, ?_⟩
    · rw [Prod.snd_add]; mist
    · rw [Prod.snd_add, add_sub_add_comm]; mist
  mul_mem' := by
    rintro v u ⟨hv,z,hz,hz',h⟩ ⟨hu,t,ht,ht',k⟩
    refine ⟨?_, z*t, R.mul_mem hz ht, by mist, ?_⟩
    · rw [Prod.snd_mul]; mist
    · rw [Prod.snd_mul, show v.2 * u.2 - z*t = (v.2-z)*u.2 + z*(u.2-t) by ring]; mist
  neg_mem' := by
    rintro v ⟨hv,z,hz,hz',h⟩
    refine ⟨?_, -z, R.neg_mem hz, by mist, ?_⟩
    · rw [Prod.snd_neg]; mist
    · rw [Prod.snd_neg, ← neg_sub']; mist

end Ring

variable (X : AV) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Multilinear test on primitive representatives. -/
@[expose] public def probe (w : World) (m : ι → ℕ) (b : ι → X) (a : (ι → X.ι) → ℂ) (x : X) : ℝ :=
  w.v (∑ i, a i * ∏ j, frame X w (m j • x + b j) (i j))

/-- Probe separating two points at level δ. -/
@[expose] public def Distinguish (w : World) (K : Amb) (δ : ℝ) (x y : X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (m : I → ℕ) (b : I → X) (a : (I → X.ι) → ℂ),
    (∀ j, X.Rat K (b j)) ∧ (∀ i, a i ∈ K) ∧ (∀ i, w.v (a i) ≤ 1) ∧
    probe X w m b a x ≤ δ ∧ δ < probe X w m b a y

variable {p : Nat.Primes} {e : Pad p} {F K L : Amb} {ε δ : ℝ}

private theorem compatible (hKL : K ≤ L) (d : X.Defined L) (hδ : 0 ≤ δ) (hε : ε ≤ δ)
    {φ : ℂ → ℂ} (c : Continuation K L e ε φ)
    {x y : X} (hx : X.Rat (L ⊔ ur e) x) :
    let w := World.fin e
    (∀ (m : ℕ) (b : X), X.Rat (K ⊔ ur e) b →
      w.sup (φ ∘ frame X w (m • x + b) - frame X w (m • y + b)) < δ) →
    ¬ Distinguish X w (K ⊔ ur e) δ x y := by
  intro w h
  obtain ⟨R, ck, cl, ch⟩ := c.compatible
  let S := thick w R hδ
  rintro ⟨I, _, _, m, b, a, hb, ha, ha', small, big⟩
  let z (u : X) j := frame X w (m j • u + b j)
  have hz (u : X) j i : w.v (z u j i) ≤ 1 := frame_le ..
  let P (u : X) := ∑ i, a i * ∏ j, z u j (i j)
  have hzS j i : (z x j i, z y j i) ∈ S := by
    have d' : X.Defined (L ⊔ ur e) := d.mono le_sup_left
    have hr := d'.rat_add (d'.rat_nsmul (m j) hx) ((hb j).mono (sup_le_sup_right hKL _))
    refine ⟨hz y j i, _, cl _ (frame_mem X w _ hr i) (hz x j i),
      (c.norm _).trans_le (hz x j i), ?_⟩
    have lt := h (m j) (b j) (hb j)
    rw [w.sup_sub_comm] at lt
    exact (w.le_sup (z y j - φ ∘ z x j) i).trans lt.le
  have mem : (P x, P y) ∈ S := by
    have he : (P x, P y) = ∑ i, (a i, a i) * ∏ j, (z x j (i j), z y j (i j)) := by
      ext <;> simp [P, Prod.fst_sum, Prod.snd_sum, Prod.fst_prod, Prod.snd_prod]
    rw [he]
    exact sum_mem fun i _ => S.mul_mem
      ⟨ha' i, _, ck _ (ha i) (ha' i), ha' i, by simpa⟩ (prod_mem fun j _ => hzS j _)
  obtain ⟨-, t, ht, -, near⟩ := mem
  change w.v (P y - t) ≤ δ at near
  have h₁ : w.v (φ (P x)) ≤ δ := (c.norm _).trans_le small
  have h₂ : w.v (t - φ (P x)) ≤ δ := (ch ht).trans hε
  change δ < w.v (P y) at big
  mist only [near, h₁, h₂, big]

/-- Uniform bound on local differents via separation. -/
public theorem diff_bound [MetricKit] [X.Standard] [X.Algebraic] [NumberField F]
    (d : X.Defined F) {r s : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hrs : r < s) (hs : s ≤ 1) :
    ∃ C : ℝ, ∀ (K L : Amb) [NumberField K] [NumberField L], F ≤ K → K ≤ L →
      ∀ (p : Nat.Primes) (e : Pad p),
      let w := World.fin e
      ∀ x, X.Rat (L ⊔ ur e) x →
      (∀ g ∈ inertia e, Fixes g K → X.chord w x (X.act g x) ≤ s → Fixes g L) →
      (∀ y, r < X.chord w x y → X.chord w x y ≤ s →
        Distinguish X w (K ⊔ ur e) δ x y) →
      localDiff L e ≤ localDiff K e + C := by
  obtain ⟨ε, hε, hεδ, carry⟩ := transfer X d hδ
  refine ⟨-Real.log ε, ?_⟩
  intro K L _ _ hK hL p e w x hx sep test
  rw [← sub_eq_add_neg]
  by_contra! hd
  have rpos := hδ.le.trans hδr
  have spos := rpos.trans hrs.le
  have cont := exists_continuation hL rpos hrs hε (by mist only [hεδ, hδr, hrs, hs]) hd
    (frame_mem X w x hx) (frame_le X w x)
  obtain ⟨φ, c, hφ, i, hi⟩ := cont (fun g hg fix small =>
    sep g hg fix ((chord_le_frame X w x _
      (frame_conj X w x ((d.mono hK).pv fix))).trans (w.sup_le spos small)))
  obtain ⟨y, near, all⟩ := carry p e K L hK hL φ c x hx
  let z := frame X w x
  have hs' : w.sup (φ ∘ z - z) ≤ s := w.sup_le spos hφ
  have hr' : r < w.sup (φ ∘ z - z) := hi.trans_le (w.le_sup (φ ∘ z - z) i)
  have eq : X.chord w x y = w.sup (φ ∘ z - z) := by
    rw [← frame_dist, w.sup_sub_comm]
    apply w.sup_eq_of_sub_lt
    rw [sub_sub_sub_cancel_right, w.sup_sub_comm]
    exact near.trans (hδr.trans_lt hr')
  exact compatible X hL (d.mono (hK.trans hL)) hδ.le hεδ c hx all
    (test y (by rwa [eq]) (by rwa [eq]))

end SAV.Trap
