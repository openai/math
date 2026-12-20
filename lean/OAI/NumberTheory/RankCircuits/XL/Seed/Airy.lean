module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Duet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

lemma Pale.pi (h : Pale p B) (X : Type) [Finite X] : Pale p (X → B) :=
  have := h.fin
  ⟨inferInstance, fun _ ↦ funext fun _ ↦ h.kills _⟩

namespace Dance

lemma Sync.mono (u : r.Sync s i) (ord : Nat.card G = p) (h : Pale p A)
    (det : ∀ x ∈ r.still, i x = 0 → x = 0) : Injective i := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have cp : (p:ℕ).Coprime (Nat.card i.ker) := by
    rw [p.2.coprime_iff_not_dvd]
    intro dvd
    have := h.fin
    let _ : MulAction G i.ker :=
      { smul := fun g ↦ u.ker g
        one_smul := u.ker.one
        mul_smul := u.ker.mul }
    have pg := IsPGroup.of_card (p := p) (n := 1) (by rw [ord,pow_one])
    obtain ⟨x,hx,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      i.ker dvd (a := 0) (fun g ↦ map_zero (u.ker g))
    have fx : x.val ∈ r.still := fun g _ ↦ congrArg Subtype.val (hx g)
    exact ne (Subtype.ext (det _ fx x.2).symm)
  have d := addOrderOf_dvd_natCard (⟨a,ha⟩ : i.ker)
  suffices e : (⟨a,ha⟩ : i.ker) = 0 from congrArg Subtype.val e
  rw [← AddMonoid.addOrderOf_eq_one_iff]
  apply Nat.eq_one_of_dvd_one
  rw [← cp.gcd_eq_one]
  exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero ((h.sub i.ker).kills _)) d

variable [Finite G]
variable {Q : Subgroup G}

/-- Sweep reaches the fixed elements. -/
def Airy (r : Dance G A) (Q : Subgroup G) := r.fixed Q ≤ (r.sweep Q).range

def breeze (r : Dance G A) (Q : Subgroup G) (f : A →+ B) : A →+ Q → B where
  toFun x g := f (r g x)
  map_zero' := funext fun _ ↦ by rw [map_zero,map_zero]; rfl
  map_add' := fun _ _ ↦ funext fun _ ↦ by rw [map_add,map_add]; rfl

omit [Finite G] in
lemma breeze_apply (x : A) (g : Q) (f : A →+ B) :
    breeze r Q f x g = f (r g x) := rfl

lemma Airy.bij (e : r.Airy Q) (ord : Nat.card Q = p)
    (h : Pale p A) {f : A →+ r.fixed Q}
    (inv : LeftInverse f (r.fixed Q).subtype) :
    Bijective (breeze r Q f) := by
  let _ := Fintype.ofFinite Q
  have := h.fin
  let move : Move Q Q := ⟨fun g x ↦ x * g⁻¹,by simp,by simp [mul_assoc]⟩
  let act := move.row (r.fixed Q)
  have app (g x : Q) y : act g y x = y (x*g) := by
    change y (_ * g⁻¹⁻¹) = _
    rw [inv_inv]
  let a := r.pre Q.subtype
  have u : a.Sync act (breeze r Q f) := fun g x ↦ funext fun k ↦ by
    rw [app,breeze_apply,breeze_apply,Q.coe_mul,r.mul]; rfl
  refine (u.mono ord h ?_).bijective_of_nat_card_le ?_
  · intro x hx hz
    let y : r.fixed Q := ⟨x,fun g hg ↦ still_mem.mp hx ⟨g,hg⟩⟩
    have : y = 0 := by
      rw [← inv y]
      have h1 := congrFun hz 1
      rw [breeze_apply,Q.coe_one,Dance.one] at h1
      exact h1
    exact congrArg Subtype.val this
  let sw := (r.sweep Q).codRestrict _ (r.sweep_fixed Q)
  obtain ⟨s,hs⟩ := h.right (i := sw) (by
    intro x; obtain ⟨a,ha⟩ := e x.2
    exact ⟨a,Subtype.ext ha⟩)
  let j : (Q → r.fixed Q) →+ A :=
    { toFun := fun y ↦ ∑ g : Q, r g (s (y g⁻¹))
      map_zero' := by simp
      map_add' := by simp [Finset.sum_add_distrib] }
  have v : act.Sync a j := fun g y ↦ by
    change ∑ k : Q, r k (s (act g y k⁻¹)) = r g (∑ k : Q, r k (s (y k⁻¹)))
    rw [map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun k ↦ ?_)).symm
    rw [Equiv.coe_mulLeft, app,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,Q.coe_mul,r.mul]
  refine Nat.card_le_card_of_injective _ (v.mono ord ((h.sub _).pi _) ?_)
  intro y hy hz
  have const (k : Q) : y k = y 1 := by
    have eq := congrFun (still_mem.mp hy k) 1
    rwa [app,one_mul] at eq
  have : j y = r.sweep Q (s (y 1)) := by
    rw [sweep_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun x ↦ r k.val (s x)) (const _)
  funext k
  rw [const k,← hs (y 1)]
  exact Subtype.ext (this.symm.trans hz)

lemma Airy.contract (e : r.Airy Q) (ord : Nat.card Q = p) (h : Pale p A) [Fintype Q] :
    ∃ m : A →+ A, ∀ x, ∑ g : Q, r g (m (r (g.val)⁻¹ x)) = x := by
  obtain ⟨f,hf⟩ := h.left (r.fixed Q).subtype_injective
  let b := r.breeze Q f
  have bij := e.bij ord h hf
  obtain ⟨s,hs⟩ := h.right bij.surjective
  let k : A →+ Q → r.fixed Q :=
    { toFun := fun x g ↦ if g = 1 then f x else 0
      map_zero' := by ext; simp
      map_add' := fun x y ↦ funext fun g ↦ by rw [map_add,Pi.add_apply]; split <;> simp }
  refine ⟨s.comp k,fun x ↦ bij.injective (funext fun j ↦ ?_)⟩
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single j⁻¹]
  · rw [breeze_apply,breeze_apply,← r.mul,Q.coe_inv,mul_inv_cancel,Dance.one,
      AddMonoidHom.comp_apply,inv_inv]
    have eq := congrFun (hs (k (r j x))) 1
    rw [breeze_apply,Q.coe_one,Dance.one] at eq
    exact eq.trans (ite_eq_left rfl)
  · intro g _ ne
    rw [breeze_apply,← r.mul,← Q.coe_mul,AddMonoidHom.comp_apply]
    exact (congrFun (hs _) (j*g)).trans (ite_eq_right (mt mul_eq_one_iff_eq_inv'.mp ne))
  · simp

lemma Airy.duet_left (e : r.Airy Q) (ord : Nat.card Q = p) (h : Pale p A) (s : Dance G B) :
    (r.duet s).Airy Q := by
  let _ := Fintype.ofFinite Q
  obtain ⟨m,hm⟩ := e.contract ord h
  intro f hf
  refine ⟨f.comp m,DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [sweep_apply,AddMonoidHom.finsetSum_apply]
  calc
    _ = f (∑ g : Q, r g (m (r (g.val)⁻¹ x))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ ((duet_fix _ _).mp (hf _ g.2) _).symm
    _ = _ := by rw [hm]

lemma Airy.duet_right (e : s.Airy Q) (ord : Nat.card Q = p) (h : Pale p B) (r : Dance G A) :
    (r.duet s).Airy Q := by
  let _ := Fintype.ofFinite Q
  obtain ⟨m,hm⟩ := e.contract ord h
  intro f hf
  refine ⟨m.comp f,DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [sweep_apply,AddMonoidHom.finsetSum_apply]
  refine Eq.trans ?_ (hm (f x))
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [duet_apply,AddMonoidHom.comp_apply,(duet_fix _ _).mp (hf _ (Q.inv_mem g.2))]

lemma Airy.pull (e : s.Airy Q) (u : r.Sync s i) (bij : Bijective i) :
    r.Airy Q := by
  intro a ha
  obtain ⟨x,hx⟩ := e (u.map_fixed ha)
  obtain ⟨y,rfl⟩ := bij.surjective x
  exact ⟨y,bij.injective ((u.map_sweep Q y).trans hx)⟩

lemma Airy.push (e : r.Airy Q) (u : r.Sync s i) (bij : Bijective i) :
    s.Airy Q := by
  intro b hb
  obtain ⟨a,rfl⟩ := bij.surjective b
  obtain ⟨x,hx⟩ := e ((u.fixed_iff bij.injective Q _).mp hb)
  exact ⟨i x,by rw [← u.map_sweep,hx]⟩

lemma Airy.prod (e : r.Airy Q) (f : s.Airy Q) : (r.prod s).Airy Q := by
  rintro ⟨a,b⟩ h
  have ha : a ∈ r.fixed Q := fun k hk ↦ congrArg Prod.fst (h k hk)
  have hb : b ∈ s.fixed Q := fun k hk ↦ congrArg Prod.snd (h k hk)
  obtain ⟨x,hx⟩ := e ha
  obtain ⟨y,hy⟩ := f hb
  exact ⟨(x,y), by rw [product_sweep]; exact Prod.ext hx hy⟩

lemma airy_row {X : Type} (m : Move G X) (h : ∀ x, m.Free Q x) :
    (m.row A).Airy Q :=
  fun x hx ↦ ⟨_,m.sweep_slice Q x ((m.row_fixed Q x).mp hx) (fun x _ ↦ h x)⟩
