module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Site.Coincide
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Site.Measure
import OAI.NumberTheory.Langlands.WeightMonodromy.Reed.Sheet

/-!
# Stamp

Package the finite local masters as stamps; one stamp works for all sites
and all widths and temperatures. They can be chosen on any cofinal tower
of base optics.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open ArithmeticGeometry.Langlands

open EN Mesh Thick _root_.NumberField Filter

/-- A layer and its finite laws. -/
structure Stamp (g : Geo finiteKit) (q : Nat.Primes) [Fact q.val.Prime] where
  print {K : GField} : Site K q → StepProfile K.G → ℝ → ℝ → Echo g (𝓞 K)

namespace Stamp

variable {q : Nat.Primes} [Fact q.val.Prime]
    {g : Geo finiteKit} {K : GField} (A : Stamp g q) (D : Jets g q) (j : ℕ)

structure Law (w : Site K q) : Prop where
  bound (x d t) : (A.print w x d t).Bound (max t 0 * N j)
  drop (x d t) {u} (hu : 0 ≤ u) :
    (A.print w x d t).drop (u * N j) = A.print w x d (t-u)
  mono {x y d e t u} (le : x ≤ y) (de : d ≤ e) (tu : t ≤ max u 0) :
    A.print w x d t ≤ A.print w y e u
  len (x d t) :
    (A.print w x d t).len =
      ((snapped x (N j)).mass + tileDepth q d j * K.d * L q) * (max t 0 * N j)
  box (J : Band K.G) (u t) :
    A.print w (J.profile u) 0 t =
      (D.slots K w.emb).box J Set.univ (steps u j) (t * N j)
  vertical (d t) :
    A.print w 0 d t = Echo.tap g ((tile K q d).red j).toAddMonoidHom (max t 0 * N j)
  shift (x) {d} (hd : 0 ≤ d) (t) {δ : Digits} (hδ : 0 ≤ δ) :
    let P := (A.print w x (d + δ q) t).pull (.mulLeft (δ.factor j : 𝓞 K))
    A.print w x d t ≤ P ∧
      P.len ≤ (A.print w x d t).len + K.d * L q * (max t 0 * N j)
  through {K' : GField} (w' : Site K' q) (h : K ≤ K')
    (he : w'.emb.comp (GField.incl h) = w.emb)
    (x : StepProfile K.G) (d t : ℝ) (ξ : 𝓞 K') :
    (A.print w' (x.comap (GField.res h)) d t).pull (inclMul h ξ) ≤ A.print w x d t
  fits (x) {d} (hd : 0 ≤ d) {t} (ht : 0 < t)
    (b : Port K) (h : w.Holds x d t b j) :
    (A.print w x d t).Fits (b.red j).toAddMonoidHom
  divides {x d y e t}
    (h : ∀ s ∈ shell q, Site.Divides s (w.coeff x d j s) (w.coeff y e j s) (t * N j))
    {u} (hu : 0 ≤ u) (le : u < t) :
    A.print w x d u ≤ A.print w y e u
  clash {x y d c b} (hc : w.SplitCost x y d c b) (hd : 0 ≤ d) (t : ℝ) :
    let P := A.print w x 0 t
    let Q := A.print w y d t
    P.len + Q.len ≤ (P ⊔ Q).len + c*b*x.cost*N j^2

def Valid := ∀ {K : GField} (w : Site K q), A.Law D j w

open MT

/-- Finite upstream supply. -/
class Raw : Prop where
  console (B : Bank) [B.OK] : Echo.Console B
  reed {B : Bank} [B.OK] {q : ℕ} [Fact q.Prime] {m : Mode}
    (O : Optic B q m) [O.OK] : Nonempty (Reed O)

open scoped Echo.Console in
lemma exists_valid [BoxBranchAPI] [Raw] (hd : Built .base D) :
    ∃ A : Stamp g q, A.Valid D j := by
  cases hd with
  | @mk B _ O _ =>
    have := Raw.console B
    obtain ⟨R,e⟩ := makeJets_eq O (Raw.reed O)
    rw [e]
    refine ⟨⟨fun w => R.sheet w j⟩, fun {K} w => ?_⟩
    exact {
      bound := R.sheet_bound w j
      drop := R.sheet_drop w j
      mono := R.sheet_mono w j
      len := R.sheet_len w j
      box := R.sheet_box w j
      vertical := R.sheet_vertical w j
      shift := R.sheet_shift w j
      through := R.sheet_through w j
      fits := R.sheet_fits w j
      divides := R.sheet_divides w j
      clash := by
        intros x y d c b hc h t
        dsimp only
        rw [← Echo.valuation]
        exact add_le_add le_rfl (R.clash w hc h j t)
    }

instance : Nonempty (Stamp g q) := ⟨⟨fun _ _ _ _ => ⊥⟩⟩

end Stamp

variable {q : Nat.Primes} [Fact q.val.Prime]
    {K : GField} {gs : ℕ → Geo finiteKit}

/-- A series of jets, equipped with stamps. -/
structure Batch (gs : ℕ → Geo finiteKit) (q : Nat.Primes) [Fact q.val.Prime] where
  jets : ∀ j, Jets (gs j) q
  stamp : ∀ j, Stamp (gs j) q
  built : ∀ᶠ j in U.f, Built .base (jets j)
  valid : ∀ᶠ j in U.f, (stamp j).Valid (jets j) j

namespace Batch

open Topology

lemma choose [BoxBranchAPI] [Stamp.Raw] (d : ∀ j, Jets (gs j) q)
    (h : ∀ᶠ j in U.f, Built .base (d j)) :
    ∃ B : Batch gs q, B.jets = d :=
  ⟨⟨d,fun j => Classical.epsilon (fun A => A.Valid (d j) j),
    h, h.mono fun j hj => Classical.epsilon_spec (Stamp.exists_valid (d j) j hj)⟩,rfl⟩

variable (B : Batch gs q) (w : Site K q)

abbrev run (x : StepProfile K.G) (d t : ℝ) (j : ℕ) :=
  (B.stamp j).print w x d t

lemma len (x) {d} (hd : 0 ≤ d) (t) :
    Tendsto (fun j => (B.run w x d t j).len / N j^2) U.f
      (𝓝 ((x.mass + K.d * d) * max t 0)) := by
  have r : Tendsto (fun j => (tileDepth q d j : ℝ) * K.d * L q / N j)
      U.f (𝓝 (K.d * d)) := by
    have k := ((tendsto_tileDepth q d).mul_const (K.d:ℝ)).mul_const (L q)
    rw [show Real.log q.val = L q from rfl,max_eq_left hd,mul_comm (_ / _) (K.d:ℝ),mul_assoc,div_mul_cancel₀ d (L_pos q).ne'] at k
    simpa only [div_mul_eq_mul_div] using k
  refine ((((tendsto_mass_snapped x).comp tendsto_N).add r).mul_const (max t 0)).congr'
    (B.valid.mono fun j h => ?_)
  dsimp only [Function.comp_apply,run]
  rw [(h w).len]
  have := N_pos j
  field_simp

lemma outrun [BoxBranchAPI] {x d y e δ c} (hd : 0 ≤ d)
    (h : w.Outrun x d y e δ c) {t} (ht : 0 ≤ t) (le : t < δ*c) :
    ∀ᶠ j in U.f, B.run w x d t j ≤ B.run w y e t j := by
  obtain ⟨u,hu,lu⟩ := exists_between le
  filter_upwards [B.valid,w.outrun_divides hd h lu] with j v d
  exact (v w).divides d ht hu

lemma holds (x) {d} (hd : 0 ≤ d) {t} (ht : 0 < t) :
    ∃ b : Port K, b.width = w.P.cost x + d + w.toll x * t ∧
      ∀ᶠ j in U.f, (B.run w x d t j).Fits (b.red j).toAddMonoidHom :=
  let ⟨b,h,e⟩ := w.port x hd ht.le
  ⟨b,e,B.valid.mono fun j v => (v w).fits x hd ht b (h j)⟩

end Batch
end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
