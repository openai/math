module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Gauss
import OAI.NumberTheory.RankCircuits.LT.Amp.Pivot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K (some p))

/--
Finite-place left law. Base invariant d allows changing the
right argument and rescaling the slot.
-/
structure Law (d : v.Fˣ) (F : GL2 v.F → t.J v → ℂ) : Prop where
  reed (g : GL2 v.F) : t.Reed v (F g)
  dia (a : v.Fˣ) (g : GL2 v.F) : F (diagA a * g) = F g
  up (a : v.F) (g : GL2 v.F) (x : t.J v) :
    F (upper a * g) x = t.chirp v (a / (det g * d : v.Fˣ).val) x * F g x
  flip (g : GL2 v.F) (y : t.J v) :
    t.whirl v (det g * d : v.Fˣ).val (F g) y =
      t.strike v (det g * d : v.Fˣ).val⁻¹ * F (turn * g) y

lemma law_zero (d : v.Fˣ) : t.Law v d (fun _ _ => 0) :=
  ⟨fun _ => t.reed_zero v, fun _ _ => rfl, by simp, by simp [whirl_zero]⟩

variable {t v} {d : v.Fˣ} {F G : GL2 v.F → t.J v → ℂ}

lemma Law.add (h : t.Law v d F) (k : t.Law v d G) :
    t.Law v d (fun g x => F g x + G g x) where
  reed g := (h.reed g).add (k.reed g)
  dia _ _ := by rw [h.dia,k.dia]
  up _ _ _ := by rw [h.up,k.up,mul_add]
  flip g _ := by rw [whirl_add (h.reed g) (k.reed g),h.flip,k.flip,mul_add]

lemma Law.const_mul (h : t.Law v d F) (c : ℂ) :
    t.Law v d (fun g x => c * F g x) where
  reed g := (h.reed g).const_mul c
  dia _ _ := by rw [h.dia]
  up _ _ _ := by rw [h.up,mul_left_comm]
  flip _ _ := by rw [whirl_const_mul,h.flip,mul_left_comm]

lemma law_sum {ι : Type} (s : Finset ι) (P : ι → GL2 v.F → t.J v → ℂ)
    (h : ∀ i, t.Law v d (P i)) : t.Law v d (fun g x => ∑ i ∈ s, P i g x) := by
  induction s using Finset.induction_on with
  | empty => simpa using t.law_zero v d
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Law.low (h : t.Law v d F) (a : v.F) (g : GL2 v.F) (y : t.J v) :
    t.whirl v (det g * d : v.Fˣ).val (F (lower a * g)) y =
      t.chirp v (-a / (det g * d : v.Fˣ).val) y *
      t.whirl v (det g * d : v.Fˣ).val (F g) y := by
  have e : turn * lower a = upper (-a) * turn := by ext <;> simp
  have z := h.flip (lower a * g) y
  rw [map_mul,det_lower,one_mul,← mul_assoc,e,mul_assoc,h.up,map_mul,det_turn,one_mul] at z
  rw [z,h.flip,mul_left_comm]

lemma Law.uniq (h : t.Law v d F) (k : t.Law v d G) (e : F 1 = G 1) : F = G := by
  have step (g : GL2 v.F) : ∀ a, F a = G a → F (g*a) = G (g*a) := by
    induction g using GL.induct with
    | diag => intro a ha; rw [h.dia,k.dia,ha]
    | unip => intro a ha; ext1; rw [h.up,k.up,ha]
    | s =>
      intro a ha
      funext y
      apply mul_left_cancel₀ (t.strike_ne v (inv_ne_zero (det a * d).ne_zero))
      rw [← h.flip,← k.flip,ha]
    | mul _ _ ih jh =>
      intro a ha
      rw [mul_assoc]
      exact ih _ (jh a ha)
  funext g
  simpa using step g 1 e

lemma Law.right (h : t.Law v d F) (k : GL2 v.F) :
    t.Law v (det k * d) (fun g => F (g*k)) where
  reed _ := h.reed _
  dia _ _ := by rw [mul_assoc,h.dia]
  up _ _ _ := by rw [mul_assoc,h.up,map_mul,mul_assoc]
  flip _ _ := by rw [← mul_assoc _ _ d, ← map_mul,h.flip,mul_assoc turn]

lemma Law.fixed (h : t.Law v d F) (k : GL2 v.F) (hk : det k = 1) (e : F k = F 1)
    (g : GL2 v.F) : F (g*k) = F g := by
  have r := h.right k
  rw [hk,one_mul] at r
  exact congrFun (r.uniq h (by simpa)) g


lemma Law.scale (h : t.Law v d F) (u : (t.J v)ˣ) {b : v.Fˣ} (e : b * t.qU v u = d) :
    t.Law v b (fun g x => F g (u.val * x)) := by
  have val (g) : (det g * d : v.Fˣ).val =
      (det g * b : v.Fˣ).val * t.q v u.val := by
    rw [← e,← mul_assoc]; rfl
  have nz := t.q_unit v u
  refine ⟨fun g => (h.reed g).scale u, fun _ _ => by rw [h.dia], ?_, ?_⟩
  · intro a g x
    rw [h.up,chirp,chirp,val,map_mul (t.q v)]
    congr 2
    field_simp
  intro g y
  have eq : (det g * b : v.Fˣ).val⁻¹ = (det g * d : v.Fˣ).val⁻¹ * t.q v u.val := by
    rw [val]
    field_simp
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (t.mass_unit v u).ne')
  rw [← mul_assoc _ (t.strike v _),eq,
      t.strike_scale v (inv_ne_zero (det g * d).ne_zero) u, ← h.flip,whirl_def,whirl_def]
  conv_rhs => rw [t.scale_integral v u]
  congr 2
  funext x
  rw [ping_def,ping_def,cross_mul,val]
  congr 2
  field_simp


end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
