/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Rod

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096


namespace Atlas

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ} {I : Type}
variable (A : Atlas k₀ p n b)

def fee (X Y : A.Land I) (v : FinEmb k₀.K p) :=
  ∑ i, (A.g.cell i).mu * len X Y ⟨v,i⟩
def crates (j : ℕ) (I : Type) : A.Land I :=
  fun c => lanes I (c.P.crate j c.D.d)

end Atlas

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

abbrev soil (p) := z.Land p z.L
abbrev yarn (c : z.Cell p) := z.vec c z.L
abbrev Flag (p) := IPred (z.chip p)

section
variable {I : NSA.Obj.{0}}

open DeskTheory
@[internal] abbrev costs (p : HPrime) := z.k.fin p ⟶ᵢ ℝˢ

@[internal] def tab (a : z.costs p) : ℝˢ :=
  ★[k := z.k, unit := z.area]((∑ v, wt k.K * a v) / unit)

@[internal] def crates (j : ℕˢ) : z.Land p I :=
  ★[A := z.atlas p](A.crates j I)

lemma crates_master : z.crates (I := I) (p := p) (z.countMaster p) = z.sea := by
  standardize; rfl

@[internal] def req (X Y : z.Land p I) : z.costs p :=
  ★[A := z.atlas p](A.fee X Y)

lemma total_req (X Y : z.Land p I) : z.tab (z.req X Y) = z.vol X Y := by
  astd
  rw [Atlas.measure_eval, Finset.sum_div]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Atlas.fee,mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_div_assoc, mul_comm (a₀.g.cell i).b, mul_assoc _ (a₀.g.cell i).b,
    mul_div_cancel₀ _ (a₀.g.cell i).pos'.ne']

end

variable {z} {K L M N : z.soil p}
variable {c : z.Cell p}

variable {r s t : z.Pen p}

-- Notation: product, action.
instance : One (z.Pen p) := ⟨.id⟩
instance : Mul (z.Pen p) := ⟨Rod.comp⟩

namespace Rod

lemma ext (h : ∀ (c : z.Cell p) (x : z.yarn c), r.hit x = s.hit x) : r = s := by
  standardize with h; funext c; exact LinearMap.ext (h c)

@[simp] lemma one_hit (x : z.yarn c) : (1 : z.Pen p).hit x = x := id_hit ..
@[simp] lemma mul_hit (r s : z.Pen p) (x : z.yarn c) : (r*s).hit x = r.hit (s.hit x) := comp_hit ..

instance : Monoid (z.Pen p) where
  one_mul _ := ext (by simp)
  mul_one _ := ext (by simp)
  mul_assoc _ _ _ := ext (by simp)


lemma sends_one : (1 : z.Pen p).Sends K L ↔ K ≤ L := by simp [Sends,Land.le_iff]

lemma Sends.mul (h : r.Sends L M) (k : s.Sends K L) : (r*s).Sends K M := by
  intro _ _ m; rw [mul_hit]; exact h (k m)

lemma Sends.add (h : r.Sends K L) (k : s.Sends K L) : (r+s).Sends K L := by
  intro _ _ m; rw [add_hit]; exact (h m).add (k m)

lemma Sends.sub (h : r.Sends K L) (k : s.Sends K L) : (r-s).Sends K L := by
  intro _ _ m; rw [sub_hit]; exact (h m).sub (k m)

lemma Sends.sup (h : r.Sends K M) (k : r.Sends L M) : r.Sends (K ⊔ L) M :=
  r.pull_iff.mp (sup_le h.pull k.pull)
lemma Sends.inf (h : r.Sends K L) (k : r.Sends K M) : r.Sends K (L ⊓ M) :=
  r.send_iff.mp (le_inf h.send k.send)

variable (r s)

lemma mul_pull (L) : (r*s).pull L = s.pull (r.pull L) := by
  apply le_antisymm <;> simp [Land.le_iff]

lemma mul_send (L) : (r*s).send L = r.send (s.send L) := by
  apply eq_of_forall_ge_iff; intro M
  rw [adjoint,adjoint,adjoint,mul_pull]

lemma one_send (L) : (1 : z.Pen p).send L = L :=
  eq_of_forall_ge_iff (fun _ => (send_iff _).trans sends_one)


lemma one_pull (L) : (1 : z.Pen p).pull L = L :=
  eq_of_forall_le_iff (fun _ => (pull_iff _).trans sends_one)

end Rod


end Params
end OAI.NumberTheory.RankCircuits.Square
