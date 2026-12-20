module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Flight
public import OAI.NumberTheory.RankCircuits.XL.Seed.Breath

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Dance

/-- Divisor and face data. -/
abbrev Cardboard (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) :=
  Track K S × Face K

variable {K : Type} [Field K] [NumberField K] {S : Finset Nat.Primes}

def cardboard : Dance (Deck K) (Cardboard K S) := tracks.prod faces

lemma softSmooth {A : Type*} [AddCommGroup A] (q : D K →+ A) :
    Smooth (over K S) q ↔ ∃ r > 0, ∀ x : Token K, Soft S r (x.raw-1) → q (divAdd x) = 0 := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨r,pos,b⟩ := near_of_soft (S := S) (F := deep (over K S) n) (by simp)
    exact ⟨r,pos,fun x hx ↦ h x.toMul (b x.raw hx)⟩
  · rintro ⟨r,pos,h⟩
    obtain ⟨n,b⟩ := soft_of_near K S pos
    exact ⟨n,fun x hx ↦ h (.ofMul x) (b _ hx)⟩

namespace Breath
variable (b : Breath K S)

def ink : b.U →+ Track K S :=
  (lay S).comp (divAdd.comp b.U.subtype)

lemma ink_val (x : b.U) : (b.ink x).val = divAdd x.val :=
  ((calm_away x.val.ne).mp (b.calm _ x.prop)).lay

lemma ink_sync : b.action.Sync tracks b.ink := fun g x ↦ (tracks_div S g x.val.raw).symm

lemma ink_quot {A : Type*} [AddCommGroup A] (q : Track K S →+ A)
    (surj : Function.Surjective q) (kill : ∀ x, q (b.ink x) = 0) :
    IsSmoothQuot (over K S) (q.comp (lay S)) where
  smooth := by
    obtain ⟨r,hr,h⟩ := b.open_ball
    exact (softSmooth _).mpr ⟨r,hr,fun x hx ↦ kill ⟨x,h _ hx⟩⟩
  onto a := by
    obtain ⟨J,e⟩ := surj a
    exact ⟨J.val,J.prop,by simpa⟩

def motion := b.action.prod (trivial (Deck K) ℤ)

lemma clear (Q : Subgroup (Deck K)) : b.motion.Clear Q :=
  (b.rises Q).prod (clear_int Q)

variable (d : ℕ+)

def pass : b.U × ℤ →+ Scroll K :=
  b.U.subtype.prodMap (d.val • AddMonoidHom.id ℤ)

lemma pass_apply (x) : b.pass d x = (x.1.val,d.val • x.2) := rfl

def print : b.U × ℤ →+ Cardboard K S :=
  (b.ink.comp (AddMonoidHom.fst _ _)).prod
    (Nat.card (Deck K) • (etch.comp (b.pass d)))

lemma print_apply (x) :
    b.print d x = (b.ink x.1, Nat.card (Deck K) • etch (b.pass d x)) := rfl

lemma print_sync : b.motion.Sync cardboard (b.print d) := by
  intro g x
  exact Prod.ext (b.ink_sync g x.1) (show Nat.card (Deck K) • etch (scrolls g (b.pass d x)) =
    faces g (Nat.card (Deck K) • etch (b.pass d x)) by rw [etch_sync,map_nsmul])

abbrev Registry := Cardboard K S ⧸ (b.print d).range

def record : Cardboard K S →+ b.Registry d := QuotientAddGroup.mk' _

def turn : Dance (Deck K) (b.Registry d) :=
  cardboard.quotient (b.print_sync d).stable_range

lemma short : Short b.motion cardboard (b.turn d) (b.print d) (b.record d) where
  left := b.print_sync d
  right := cardboard.sync_quot _
  surj := QuotientAddGroup.mk'_surjective _
  exact _ := QuotientAddGroup.eq_zero_iff _
  inj := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    rw [b.print_apply, Prod.mk_eq_zero] at e
    have h := b.faithful (b.pass d x) x.1.prop (show divAdd x.1.val = 0 by
      rw [← ink_val,e.1]; rfl) ((smul_eq_zero.mp e.2).resolve_left Nat.card_pos.ne')
    rw [pass_apply, Prod.mk_eq_zero] at h
    exact Prod.ext (Subtype.ext h.1) ((smul_eq_zero.mp h.2).resolve_left d.pos.ne')

def file : Track K S →+ b.Registry d := (b.record d).comp (AddMonoidHom.inl _ _)
def bind : Face K →+ b.Registry d := (b.record d).comp (AddMonoidHom.inr _ _)

lemma file_sync : tracks.Sync (b.turn d) (b.file d) := by
  intro g x
  change b.record d (_,_) = b.turn d g (b.record d (_,_))
  rw [← (b.short d).right]
  simp [cardboard,Dance.prod_apply]

lemma bind_sync : faces.Sync (b.turn d) (b.bind d) := by
  intro g x
  change b.record d (_,_) = b.turn d g (b.record d (_,_))
  rw [← (b.short d).right]
  simp [cardboard,Dance.prod_apply]

lemma join (J) (w) : b.file d J + b.bind d w = b.record d (J,w) := by
  change b.record d (J,0) + b.record d (0,w) = _
  rw [← map_add]
  simp

lemma ink_join (x) :
    b.file d (b.ink x.1) +
      b.bind d (Nat.card (Deck K) • etch (b.pass d x)) = 0 := by
  rw [join]; exact (b.short d).vanish x

lemma multiples {x : Token K} (hx : divAdd x = 0) :
    ∃ z : ℤ, z ≠ 0 ∧ z • x ∈ b.U := by
  obtain ⟨r,hr,p⟩ := b.open_ball
  obtain ⟨n,h⟩ := soft_of_near K S hr
  let F := deep (over K S) n
  have nn := deep_nn (over K S) n
  have e (z : ℤ) : divisor (Token.raw (z • x)) = 0 := by rw [← div_token,map_zsmul,hx,smul_zero]
  choose i hi using fun z ↦ D.rep_cover 0 nn
    ((lat_iff (Token.ne _)).mpr (e z).ge)
  obtain ⟨a,c,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite i
  refine ⟨a-c,sub_ne_zero.mpr ne,p _ (h _ ?_)⟩
  have hc : Tight F.bad 0 (Token.raw (c • x)) := Tight.of_away (Token.ne _)
    (by rw [e,sub_self]; exact Away.zero _)
  have := sub_mem (hi a) (hi c)
  rw [eq, sub_sub_sub_cancel_right] at this
  rw [sub_smul,Token.sub]
  exact hc.near_div (fun v _ ↦ V.lat.mp this v)

lemma finite_bind : Finite (b.bind d).range := by
  have fg : Module.Finite ℤ (b.bind d).range := Module.Finite.of_surjective
    (b.bind d).rangeRestrict.toIntLinearMap (b.bind d).rangeRestrict_surjective
  obtain ⟨k,hk,t⟩ := etch_hit (K := K)
  apply Module.finite_of_fg_torsion
  rintro ⟨v,w,rfl⟩
  obtain ⟨x,hx,e⟩ := t w
  obtain ⟨z,ne,hz⟩ := b.multiples hx
  let y : b.U × ℤ := (⟨_,b.U.nsmul_mem hz d.val⟩, z • x.2)
  have ep : b.pass d y = d.val • (z • x) := rfl
  have zero : b.ink y.1 = 0 := Subtype.ext (by
    rw [ink_val]
    change divAdd (_ • (_ • _)) = 0
    rw [map_nsmul,map_zsmul,hx,smul_zero,smul_zero])
  have h := b.ink_join d y
  rw [zero,map_zero,zero_add,ep,map_nsmul etch,map_zsmul,e,map_nsmul,map_nsmul,
    map_zsmul,map_nsmul] at h
  refine ⟨⟨(Nat.card (Deck K) : ℤ) * (d.val * (z * k)), mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩,
    Subtype.ext ?_⟩
  · exact mul_ne_zero (Int.natCast_ne_zero.mpr Nat.card_pos.ne') (mul_ne_zero
      (Int.natCast_ne_zero.mpr d.pos.ne') (mul_ne_zero ne (Int.natCast_ne_zero.mpr hk.ne')))
  · change (_ * (_ * (_ * _)) : ℤ) • b.bind d w = 0
    simpa only [mul_smul,natCast_zsmul]

instance : Finite (b.Registry d) := by
  have := b.finite_bind d
  let q := QuotientAddGroup.mk' (b.bind d).range
  have zero w : q (b.bind d w) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  have : Finite (b.Registry d ⧸ (b.bind d).range) := by
    refine (b.ink_quot (q.comp (b.file d)) ?_ ?_).finite
    · intro x
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (b.bind d).range x
      obtain ⟨⟨J,w⟩,rfl⟩ := (b.short d).surj x
      exact ⟨J,show q _ = q _ by rw [← join,map_add,zero]; exact (add_zero (q _)).symm⟩
    · intro x
      have := congrArg q (b.ink_join d (x,0))
      rw [map_add,zero,map_zero] at this
      exact (add_zero (q _)).symm.trans this
  exact Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
    (s := (b.bind d).range)).symm

end Breath

end OAI.NumberTheory.RankCircuits.XL.Seed
