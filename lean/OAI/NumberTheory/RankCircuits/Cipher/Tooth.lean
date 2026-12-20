module
public import OAI.NumberTheory.RankCircuits.Cipher.Decode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Cipher
open EC

variable (ℓ : ℕ) [NeZero ℓ]

def tooth (p : Pt) : Grid ℓ :=
  ⟨p - DivisibleBy.div (ℓ • p) ℓ, mem_grid.mpr (by
    rw [smul_sub,DivisibleBy.div_cancel _ (NeZero.ne ℓ),sub_self])⟩

theorem tooth_sub (p : Pt) (q : Grid ℓ) :
    tooth ℓ (p-q) = tooth ℓ p - q := by
  apply Subtype.ext
  simp [tooth,smul_sub,Grid.val_killed]
  abel

/-- Encode one pair of masked bits. -/
def mold : (Bool → ZMod ℓ) ≃+ Grid ℓ :=
  AddEquiv.trans
    ⟨Equiv.boolArrowEquivProd _,fun _ _ => rfl⟩
    Grid.ofPair

def keypin (b : Bool) : Grid ℓ := mold ℓ (Pi.single b 1)

theorem keypin_sum (x : Bool → ZMod ℓ) :
    ∑ b, (x b).val • keypin ℓ b = mold ℓ x := by
  simp only [keypin,← map_nsmul,← map_sum]
  congr 1
  ext b : 1
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ h; simp [h.symm]
  · simp

end Cipher

namespace Igneous.Rack.Mill
open EC Cipher
variable {E : Env} {u : Job E} {r : Rack}
variable (u) (a : r.Row) (j : ℕ)

/-- Scale the row so the given digit lives in its ℓ-torsion. -/
def scaled : r.Letter u a.1 →+ Pt :=
  (nsmulAddMonoidHom (E.ℓ ^ j)).comp (grid _).subtype

def linear : r.Letters u →+ Pt := (scaled u a j).comp (Pi.evalAddMonoidHom _ a)

def cog (y : r.Letters u) : Grid E.ℓ := tooth _ (linear u a j y)

def turnSpan := E.ℓ ^ (r.height u a.1 - j)

theorem turnSpan_dvd : turnSpan u a j ∣ u.d := by
  rw [← r.side_cut u a.1]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le ..)) _

theorem linear_turnSpan (y) : turnSpan u a j • linear u a j y = 0 := by
  change _ • ((E.ℓ ^ j) • (y a : Pt)) = 0
  rw [← mul_smul,turnSpan,← pow_add,← mem_grid]
  apply grid_mono (m:=_) _ (y a).property
  apply pow_dvd_pow; omega

theorem cog_turnSpan (y z) :
    cog u a j (y + turnSpan u a j • z) = cog u a j y := by
  rw [cog,map_add,map_nsmul,linear_turnSpan,add_zero,cog]

variable (h : j < r.height u a.1)

include h in
theorem turnSpan_eq : turnSpan u a j * E.ℓ ^ j = r.side u a.1 := by
  rw [turnSpan,← pow_add,Nat.sub_add_cancel h.le,side]

theorem chop_onto (i : r.Level) : Function.Surjective (r.chop u i) := by
  have c := r.side_cut u i
  have e : r.cut u i ≠ 0 := right_ne_zero_of_mul (by rw [c]; exact NeZero.ne _)
  intro x
  let p := DivisibleBy.div (x : Pt) (r.cut u i)
  have t : r.cut u i • p = x := DivisibleBy.div_cancel _ e
  have s : u.d • p = 0 := by rw [← c,mul_smul,t,Grid.val_killed]
  exact ⟨⟨p,s⟩,Subtype.ext t⟩

include h in
theorem feed (x : Grid E.ℓ) :
    ∃ y, scaled u a j (r.chop u a.1 y) = x := by
  let p := DivisibleBy.div (x : Pt) (E.ℓ ^ j)
  have t : E.ℓ ^ j • p = x := DivisibleBy.div_cancel _ (NeZero.ne _)
  have s : r.side u a.1 • p = 0 := by
    rw [← turnSpan_eq u a j h,mul_smul,t,← mem_grid]
    apply grid_mono _ x.property
    exact dvd_pow_self _ (by omega)
  obtain ⟨y,hy⟩ := chop_onto u a.1 ⟨p,s⟩
  exact ⟨y,by rw [hy]; exact t⟩

include h in
theorem cog_cover : Cover (cog u a j) := by
  apply Cover.of_transitive
  intro x y
  obtain ⟨z,t⟩ := feed u a j h (x-y)
  let d : r.Letters u := Pi.single a (r.chop u a.1 z)
  have e : linear u a j d = (x-y : Grid E.ℓ) := by
    change scaled u a j (d a) = _
    rw [show d a = _ from Pi.single_eq_same ..,t]
  refine ⟨Equiv.addRight (-d),fun v => ?_⟩
  change _ ↔ tooth E.ℓ (linear u a j (v+-d)) = y
  rw [← sub_eq_add_neg,map_sub,e,tooth_sub,sub_sub_eq_add_sub, add_comm,add_sub_assoc,
      add_eq_left,sub_eq_zero,cog]

theorem linear_killed {y : r.Letters u} (t : E.ℓ • linear u a j y = 0)
    {k : ℕ} (w : j < k) : linear u a k y = 0 := by
  change E.ℓ ^ k • (y a : Pt) = _
  rw [show k = k-(j+1) + (j+1) by omega,pow_add,mul_smul,pow_succ',mul_smul,(show E.ℓ • (E.ℓ^j • (y a : Pt)) = 0 from t),smul_zero]

variable (s : r.BitSlot) (w : Fin r.batch)
include h

def pattern (h : j < r.height u a.1) (s : r.BitSlot) (w : Fin r.batch) :
    r.Pattern u (Grid E.ℓ) Bool where
  bit := ⟨fun p => (s,p.1,w,p.2),by rintro ⟨_,_⟩ ⟨_,_⟩; simp⟩
  code := mold E.ℓ
  mark b a' := if a' = a then (feed u a j h (keypin E.ℓ b)).choose else 0

local notation "P" => pattern u a j h s w

def gears := (P).strip (turnSpan u a j)
local notation "S" => gears u a j h s w

theorem ready : (S).Ready := (P).ready (Cover.equiv (mold _).toEquiv) (turnSpan_dvd ..)

theorem linear_swing (x) : linear u a j ((P).swing x) = mold E.ℓ x := by
  change scaled u a j ((P).swing x a) = _
  rw [Pattern.swing_row,map_sum,map_sum,← keypin_sum]
  simp only [pattern,↓reduceIte,map_nsmul]
  refine Eq.trans ?_ (map_sum (grid E.ℓ).subtype (fun b => (x b).val • keypin E.ℓ b) Finset.univ).symm
  exact Finset.sum_congr rfl fun b _ => by rw [(feed u a j h _).choose_spec]; rfl

theorem reads :
    ∃ d, (S).Reads (fun p => cog u a j p.2.2.1) d := by
  refine (P).reads (Cover.equiv (mold _).toEquiv) _ _ ?_ (cog_turnSpan u a j)
  intro y
  simp only [cog,map_sub,linear_swing,tooth_sub]
  exact Cover.equiv ((mold E.ℓ).toEquiv.trans (Equiv.subLeft _))

theorem locate {i p} (s' : (S).shift i p ≠ 0) :
    p.1 = a ∧ ∃ b : r.Bit, p.2 = Sum.inr b ∧ b.1 = s := by
  obtain ⟨b,e,k⟩ := (P).locate s'
  refine ⟨?_,_,e,rfl⟩
  by_contra ne
  exact k (ite_eq_right ne)

theorem hide {b} (k : (S).hide b) : b.1 = s := by
  obtain ⟨b',rfl⟩ := k; rfl

theorem card_hide : Nat.card {b // (S).hide b} = r.breadth * 2 := by
  rw [gears,(P).card_hide]; simp [Mask]

theorem before {b k} (prev : b = a → j < k) {i η}
    (m : VeilShift (S).step ((S).shift i) η) (p) :
    cog u b k (advance η p).2.2.1 = cog u b k p.2.2.1 := by
  obtain ⟨t,y,d,p'⟩ := p
  change tooth _ (linear u b k (d + modulate t y η)) = _
  suffices z : linear u b k (modulate t y η) = 0 by rw [map_add,z,add_zero]; rfl
  obtain ⟨x,supp,rfl⟩ := m
  by_cases e : b = a
  · subst b
    refine linear_killed u a j ?_ (prev rfl)
    change _ • linear u a j (modulate t y ((P).shift i + turnSpan u a j • x)) = _
    rw [map_add,map_nsmul,Pattern.modulate_shift,map_add,map_nsmul,linear_turnSpan,
      add_zero,linear_swing,Grid.val_killed]
  have z (c) : (S).shift i (b,c) = 0 :=
    by_contradiction fun h' => e (locate _ _ _ _ _ _ h').1
  change scaled u b k (r.chop u b.1 (∑ c, signal t y c •
    ((S).shift i (b,c) + (S).step • x (b,c)))) = 0
  simp [z, supp _ (z _)]

end Igneous.Rack.Mill
end OAI.NumberTheory.RankCircuits
