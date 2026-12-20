/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Finger

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq EC Igneous

abbrev Arpeggio (E : Env) (I : Obj.{0}) := I ×ᵢ Rung E

namespace Pool

variable {E : Env} {I : Obj.{0}} {g : Scale} (P : Pool E I)

structure Clear (g : Scale) (u : Query E I) : Prop extends P.Valid g u where
  literal : Literal E u.rate

structure ConcertPitch (g : Scale) : Prop extends P.Ready g where
  literal (i : I) : Literal E (P.rate i)

/-- Expand every string by all emitted octaves at minimum bandwidth.
Unused strings duplicate the fundamental. -/
@[internal] def expanded : Pool E (Arpeggio E I) :=
  mk (opack fun ir => ratio E (P.rate (ifst ir)) (isnd ir) • P.root (ifst ir))
    (opack fun ir => octaveTotal E (P.rate (ifst ir)) 0)

@[simp] theorem expanded_root (ir) :
    P.expanded.root ir = ratio E (P.rate (ifst ir)) (isnd ir) • P.root (ifst ir) := by
  standardize; rfl

@[simp] theorem expanded_rate (ir) :
    P.expanded.rate ir = octaveTotal E (P.rate (ifst ir)) 0 := by standardize; rfl

theorem Ready.expands {P : Pool E I} (h : P.Ready g) : P.expanded.ConcertPitch g := by
  have := h.small
  have := rung_small E h.scope
  exact ⟨⟨h.scope,inferInstance,
    fun ir => by rw [expanded_rate]; exact (h.fine _).total⟩,
    fun ir => by rw [expanded_rate]; exact (h.fine _).literal_total⟩

/-- Slice by string. -/
@[internal] def stringRow (v : Slant (Arpeggio E I)) (b : Tile) (i : I) : Rung E ⟶ᵢ ℤˢ :=
  opack fun r => v b (ipair i r)

@[simp] theorem stringRow_apply (v : Slant (Arpeggio E I)) (b i r) :
    stringRow v b i r = v b (ipair i r) := by standardize; rfl

@[internal] def collapseRow (v : Slant (Arpeggio E I)) : Slant I :=
  opack fun b => opack fun i => unplait E (P.rate i) (stringRow v b i)

@[simp] theorem collapseRow_apply (v b i) :
    P.collapseRow v b i = unplait E (P.rate i) (stringRow v b i) := by
  standardize; rfl

theorem collapseRow_rod [f : HFinite I] (v) :
    P.rod (P.collapseRow v) = P.expanded.rod v := by
  standardize with f
  let := Fintype.ofFinite I
  funext x
  simp only [Spectral.Pool.rod,finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
  simp only [Pi.smul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm,mul_smul,natCast_zsmul]
  congr!

@[internal] def collapse (u : Query E (Arpeggio E I)) : Query E I :=
  .mk (P.collapseRow u.vec) u.test u.rate

@[simp] theorem collapse_vec (u) : (P.collapse u).vec = P.collapseRow u.vec := by standardize; rfl
@[simp] theorem collapse_test (u) : (P.collapse u).test = u.test := by standardize; rfl
@[simp] theorem collapse_rate (u) : (P.collapse u).rate = u.rate := by standardize; rfl

variable {P}

theorem Ready.collapse_shape (h : P.Ready g) (u b i) :
    P.shape (P.collapse u) b i =
      hsum (fun r => rho E (P.rate i) r * P.expanded.shape u b (ipair i r)) := by
  rw [shape, collapse_rate, collapse_vec, collapseRow_apply, unplait_cast]
  unfold hsum hsumOn
  rw [← heval_mul _ _ (by legal)]
  congr 1
  funext r
  simp only [stringRow_apply, rho, shape, factor, expanded_rate, ifst_ipair]
  have ne : hsqrt (octaveTotal E (P.rate i) 0) ≠ 0 := by trop [(h.fine i).total]
  field_simp

theorem Ready.collapse_clear (h : P.Ready g) {u} (c : P.expanded.Clear g u) :
    P.Clear g (P.collapse u) := by
  refine ⟨⟨by simpa using c.fine, by simpa using c.priced, fun b i => ?_⟩,
      by simpa using c.literal⟩
  rw [h.collapse_shape]
  have := rung_small E h.scope
  unfold hsum hsumOn
  exact heval_mod _ (by legal) (fun r _ => ((h.fine i).rho_mod r).mul (c.mod _ _))

end Pool

end OAI.NumberTheory.RankCircuits.Harp
