module

public import OAI.NumberTheory.Langlands.Law.Swap.Glyph
import OAI.NumberTheory.Langlands.Law.Swap.Defect
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-!
# Recover original operators from the doubled exchange

We keep the scalar slots. Near invariance under the 0-to-1 arrow
through the identity, along with projections, implies near invariance
under its reverse.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Ctx Port copies

abbrev Posts (T : Word) := ∀ s, Emb (slot s) T

variable {A : Ac.{0}} [Tensor A]
  {ι : Type} {H : Bool → A} {op : ∀ s, ι → Mor (H s) (H s)}

def slotMap (op : ∀ s, ι → Mor (H s) (H s)) {X : A}
    (p : ∀ s, Port (double H s) X) (g : Glyph ι) :=
  bipro.map (fun s => (p s).insert (Glyph.act op s g))

namespace Kit

open CategoryTheory.Langlands

variable [Abel A] {T : Word} (K : Kit op)

abbrev chairs (p : Posts T) : ∀ s, Port (double H s) (K.obj T) :=
  fun s => K.seat (p s)

abbrev heads (p : Posts T) : Active T :=
  fun s => (Emb.inl ..).trans (p s)

variable [Measured A]

theorem recovery {J : Twin (K.obj T)} {r} (full : Full J r)
    (p : Posts T) (h : ∀ g, defect J (slotMap op (K.chairs p) g) ≤ r)
    (i : ι) :
    defect J (K.actions (heads p) i) ≤ 12 * r := by
  let u := K.chairs p
  let v (a b s : Bool) := (u s).insert (aid (H s) ⊗ₐ Glyph.unit A a b)
  let z (s : Bool) := (u s).insert (op s i ⊗ₐ Glyph.unit A false true)
  have vv (a b c s) : v a b s ≫ₐ v b c s = v a c s := by
    unfold v
    rw [← insert_seq, tMap_seq_tMap, Mor.aid_seq, Glyph.unit_seq]
  have rev := full.reverse (v false true) (v true false)
    (fun _ => by rw [vv,vv]) (fun _ => by rw [vv,vv])
  simp_rw [vv] at rev
  have iv : defect J (bipro.map (v true false)) ≤ 5*r := by
    have a : defect J (bipro.map (v false true)) ≤ r := h (some (.inr none))
    have b (s) : defect J (bipro.map (v s s)) ≤ r := h (some (.inl s))
    linarith only [rev,a,b false,b true]
  have zv : defect J (bipro.map z) ≤ r := h (some (.inr (some i)))
  have eq :
      bipro.map z ≫ₐ bipro.map (v true false) +
        bipro.map (v true false) ≫ₐ bipro.map z =
      K.actions (heads p) i := by
    rw [bipro.map_seq_map, bipro.map_seq_map, ← bipro.map_add, actions]
    apply congrArg bipro.map
    funext s
    unfold v z heads seat
    rw [← insert_seq, ← insert_seq, ← map_add, tMap_seq_tMap, tMap_seq_tMap, Glyph.unit_seq,
      Glyph.unit_seq, Mor.aid_seq, Mor.seq_aid, Emb.port_trans, Emb.port_inl, insert_trans,
      insert_inl]
    rw [← tMap_add, Glyph.unit_sum]
  rw [← eq]
  refine (defect_add ..).trans ?_
  exact (add_le_add ((defect_seq ..).trans (add_le_add zv iv))
    ((defect_seq ..).trans (add_le_add iv zv))).trans_eq (by ring)

variable [QLinear A] [TensorExact A]

/-- The doubled result, without recovering the original operators. -/
def Finish (ε : ℝ) : Prop :=
  ∃ T : Word, UsesSeed T ∧ 0 < len A (K.obj T) ∧
    ∃ (p : Posts T) (J : Twin (K.obj T)),
      K.Can J ∧
      Full J (ε * len A (K.obj T)) ∧
      ∀ g, defect J (slotMap op (K.chairs p) g) ≤ ε * len A (K.obj T)

theorem exchange {ε : ℝ} (pos : 0 < ε) (h : K.Finish (ε/12)) : K.Exchange ε := by
  obtain ⟨T,us,xp,p,J,can,f,g⟩ := h
  exact ⟨T,us,xp,heads p,J,can,f.mono (mul_le_mul_of_nonneg_right (by linarith) xp.le),
    fun i => (K.recovery f p g i).trans_eq (by ring)⟩

end Kit
end OAI.NumberTheory.Langlands.Law.Swap
