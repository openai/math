module

public import OAI.NumberTheory.ShaAV.Seed.Index.Interface
public import OAI.NumberTheory.ShaAV.Seed.Index.Linear
public import Mathlib.Algebra.Pointwise.Stabilizer
import OAI.NumberTheory.ShaAV.AV.Group

/-!
# Evaluating on translates

On an abelian variety `X`, take a subset `S` stable under the shifted
twisted action. At a moving point `x`, evaluate forms at **all** points
`x - s`, `s ∈ S`. This matrix has two useful properties.

* Its column matroid in a rational basis is invariant under the same
  shifted action, since differences transform by honest conjugation.
* For proper nonempty `S` cut out in degree `d`, testing forms of degree
  a fixed multiple of `d` suffices to read off the whole set `x - S` from the
  kernel. Thus knowing the kernel determines `x` up to the translation
  stabilizer. In the simple case, this is finite ambiguity.
-/

@[expose] public section
noncomputable section
namespace SAV.Index

open Module OAI.NumberTheory.ShaFiniteness

variable {X : AV}

variable {S : Set X}

open scoped Pointwise
open AddAction

/-- Stabilizer of a proper nonempty closed subset is finite, by simplicity. -/
lemma finite_stabilizer [X.Simple] (h : X.IsClosed S)
    (hne : S.Nonempty) (hp : S ≠ Set.univ) :
    (stabilizer X S : Set X).Finite := by
  letI := X.top
  set H := stabilizer X S
  refine AV.Simple.finite H ?_ ?_
  · suffices closure (H : Set X) ⊆ H by
      rw [← this.antisymm subset_closure]
      exact isClosed_closure
    have acts (s : X) (hs : s ∈ S) : Set.MapsTo (· + s) (closure (H : Set X)) S :=
      Set.MapsTo.closure_left
        (fun _ ha => (mem_stabilizer_set.mp ha s).mpr hs)
        (X.reg_add_right s).continuous h
    have neg : Set.MapsTo Neg.neg (H : Set X) H := fun _ hx => H.neg_mem hx
    intro a ha
    refine mem_stabilizer_set.mpr (fun s => ⟨fun hs => ?_, fun hs => acts s hs ha⟩)
    simpa using acts (a + s) hs (neg.closure X.reg_neg.continuous ha)
  · intro he
    obtain ⟨s, hs⟩ := hne
    apply hp
    refine Set.eq_univ_of_forall fun x => ?_
    have : x - s ∈ H := he.symm ▸ AddSubgroup.mem_top _
    have : x - s + s ∈ S := (mem_stabilizer_set.mp this s).mpr hs
    simpa using this

/-- Uniform chart condition for the difference map in each argument. -/
structure DiffCharts (X : AV) (c : ℕ) : Prop where
  left (x s : X) (d : ℕ) :
    ∃ w : X → ℂ, w x ≠ 0 ∧ ∀ f ∈ X.forms d,
      (fun y => w y * f (y - s)) ∈ X.forms (c * d)
  right (s x : X) (d : ℕ) :
    ∃ w : X → ℂ, w x ≠ 0 ∧ ∀ f ∈ X.forms d,
      (fun y => w y * f (s - y)) ∈ X.forms (c * d)

/-- Evaluate on the translate `x - S`. -/
def translate (S : Set X) (k : ℕ) (x : X) : X.forms k →ₗ[ℂ] S → ℂ where
  toFun f s := f.val (x - s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Only finitely many points give a translate map with a prescribed kernel. -/
lemma finite_fiber [X.Simple] {c d : ℕ} (hc : DiffCharts X c)
    (hne : S.Nonempty) (hp : S ≠ Set.univ)
    (hcut : ∀ x ∉ S, ∃ f ∈ X.forms d, (∀ y ∈ S, f y = 0) ∧ f x ≠ 0) (x : X) :
    {y | ∀ v, translate S (c * d) y v = 0 ↔ translate S (c * d) x v = 0}.Finite := by
  have closed : X.IsClosed S := X.isClosed_iff.mpr fun z hz => by
    by_contra hn
    obtain ⟨f, hf, h, h'⟩ := hcut z hn
    exact h' (hz d f hf h)
  have read (y z : X) :
      y - z ∈ S ↔ ∀ v, translate S (c * d) y v = 0 → v.val z = 0 := by
    constructor
    · intro h v hv
      have : v.val (y - (y - z)) = 0 := congrFun hv ⟨_, h⟩
      simpa using this
    · intro h
      by_contra hn
      obtain ⟨f, hf, he, hne⟩ := hcut _ hn
      obtain ⟨w, hw, hw'⟩ := hc.right y z d
      apply mul_ne_zero hw hne
      apply h ⟨_, hw' f hf⟩
      ext s
      change w (y - s) * f (y - (y - s)) = 0
      simp [he _ s.prop]
  apply ((finite_stabilizer closed hne hp).image (· + x)).subset
  intro y hy
  refine ⟨y - x, mem_stabilizer_set.mpr (fun s => ?_), sub_add_cancel y x⟩
  have : y - (x - s) ∈ S ↔ x - (x - s) ∈ S := by
    rw [read, read]
    exact forall_congr' (fun v => imp_congr (hy v) Iff.rfl)
  rwa [sub_sub_eq_add_sub, add_sub_right_comm, sub_sub_cancel] at this

/-- The independence signature of the translate map is invariant. -/
lemma signature_fixed {ι : Type*} [Finite ι] {k : ℕ} {F K : Amb}
    {hF : X.Defined F} (T : Twist (X.auto hF)) (u : X)
    (hS : ∀ g : fixer F, Fixes g.val K → ∀ x ∈ S, T.act g (u + x) - u ∈ S)
    (b : Basis ι ℂ (X.forms k))
    (hb : ∀ (g : fixer F) i x, (b i).val (X.act g.val x) = g.val ((b i).val x))
    (g : fixer F) (hg : Fixes g.val K) (x : X) :
    signature b (translate S k (T.act g (u + x) - u)) =
      signature b (translate S k x) := by
  let σ x := signature b (translate S k x)
  have sub (g : fixer F) (hg : Fixes g.val K) (x : X) :
      σ x ⊆ σ (T.act g (u + x) - u) := by
    refine signature_subset b g.val.toRingHom (fun s => ⟨⟨_, hS g hg _ s.prop⟩, fun i => ?_⟩)
    change (b i).val (T.act g (u + x) - u - (T.act g (u + s) - u)) =
      g.val ((b i).val (x - s))
    rw [sub_sub_sub_cancel_right, T.act_add_auto, T.act_add_auto, add_sub_add_left_eq_sub,
      ← GAction.act_sub]
    exact hb g i _
  refine Set.Subset.antisymm ?_ (sub g hg x)
  simpa [add_comm u, T.act_inv_act] using sub g⁻¹ hg.inv (T.act g (u + x) - u)

end SAV.Index
