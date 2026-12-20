module

public import OAI.NumberTheory.RankCircuits.XL.North.Prime
public import OAI.NumberTheory.RankCircuits.XL.Seed.Measure
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

lemma Pale.left (h : Pale p B) (mono : Injective i) :
    ∃ f : B →+ A, LeftInverse f i := by
  let _ := AddCommGroup.zmodModule h.kills
  let _ := AddCommGroup.zmodModule (h.inj (i:=i) mono).kills
  obtain ⟨f,hf⟩ := (i.toZModLinearMap p).exists_leftInverse_of_injective
    (by rw [LinearMap.ker_eq_bot]; exact mono)
  exact ⟨f.toAddMonoidHom,fun x ↦ by
    simpa only [LinearMap.id_apply,LinearMap.toAddMonoidHom_coe,
      LinearMap.comp_apply,AddMonoidHom.coe_toZModLinearMap] using DFunLike.congr_fun hf x⟩

lemma pale_aux_right (p : Nat.Primes) [Module (ZMod p) A] [Module (ZMod p) B] (onto : Surjective i) :
    ∃ f : B →+ A, RightInverse f i := by
  obtain ⟨f,hf⟩ := (i.toZModLinearMap p).exists_rightInverse_of_surjective
    (by rw [LinearMap.range_eq_top]; exact onto)
  exact ⟨f.toAddMonoidHom,fun x ↦ by
    simpa only [LinearMap.id_apply,LinearMap.toAddMonoidHom_coe,
      LinearMap.comp_apply,AddMonoidHom.coe_toZModLinearMap] using DFunLike.congr_fun hf x⟩

lemma Pale.right (h : Pale p A) (onto : Surjective i) :
    ∃ f : B →+ A, RightInverse f i := by
  let _ := AddCommGroup.zmodModule h.kills
  let _ := AddCommGroup.zmodModule (h.surj onto).kills
  exact pale_aux_right p onto

lemma Pale.duet [Finite A] (h : Pale p B) : Pale p (A →+ B) :=
  have := h.fin
  ⟨Finite.of_injective _ DFunLike.coe_injective,
    fun _ ↦ DFunLike.ext _ _ fun _ ↦ by rw [AddMonoidHom.nsmul_apply,h.kills]; rfl⟩

namespace Dance
def duet (r : Dance G A) (s : Dance G B) : Dance G (A →+ B) where
  act g :=
    { toFun := fun f ↦ (s g).comp (f.comp (r g⁻¹))
      map_zero' := DFunLike.ext _ _ fun _ ↦ map_zero (s g)
      map_add' := fun f k ↦ DFunLike.ext _ _ fun x ↦ map_add (s g) (f (r g⁻¹ x)) (k (r g⁻¹ x)) }
  one f := DFunLike.ext _ _ fun x ↦ by change s 1 (f (r _ x)) = _; simp
  mul g h f := DFunLike.ext _ _ fun x ↦ by
    change s _ (f (r _ x)) = _
    rw [s.mul,mul_inv_rev,r.mul]
    rfl

lemma duet_apply (g : G) (f : A →+ B) (x : A) :
    r.duet s g f x = s g (f (r g⁻¹ x)) := rfl

lemma duet_fix (g : G) (f : A →+ B) :
    r.duet s g f = f ↔ ∀ x, f (r g x) = s g (f x) :=
  ⟨fun e x ↦ by simpa only [duet_apply,inv_act] using DFunLike.congr_fun e.symm (r g x),
   fun e ↦ DFunLike.ext _ _ fun x ↦ by rw [duet_apply,← e,act_inv]⟩


/-- Elements fixed by the whole group. -/
abbrev still (r : Dance G A) := r.fixed ⊤

lemma still_mem {x : A} : x ∈ r.still ↔ ∀ g, r g x = x :=
  ⟨fun h g ↦ h g True.intro,fun h g _ ↦ h g⟩

lemma duet_still {f : A →+ B} :
    f ∈ (r.duet s).still ↔ r.Sync s f := by
  rw [still_mem]
  simp only [duet_fix]
  rfl

variable {L : Type} [AddCommGroup L]

lemma Sync.duet (u : r.Sync s i) (l : Dance G L) :
    (l.duet r).Sync (l.duet s) (AddMonoidHom.compHom i) :=
  fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ u ..

lemma Short.duet (e : Short r s t i j) (l : Dance G L) (h : Pale p B) :
    Short (l.duet r) (l.duet s) (l.duet t)
      (AddMonoidHom.compHom i) (AddMonoidHom.compHom j) := by
  refine ⟨e.left.duet _,e.right.duet _,?_,?_,fun f ↦ ⟨fun hf ↦ ?_,?_⟩⟩
  · exact fun f g eq ↦ DFunLike.ext _ _ fun x ↦ e.inj (DFunLike.congr_fun eq x)
  · obtain ⟨s,hs⟩ := h.right e.surj
    exact fun f ↦ ⟨s.comp f,DFunLike.ext _ _ fun _ ↦ hs _⟩
  · obtain ⟨s,hs⟩ := h.left e.inj
    refine ⟨s.comp f,DFunLike.ext _ _ fun x ↦ ?_⟩
    obtain ⟨a,ha⟩ := (e.exact (f x)).mp (DFunLike.congr_fun hf x)
    change i (s (f x)) = f x
    rw [← ha,hs]
  · rintro ⟨g,rfl⟩
    exact DFunLike.ext _ _ fun _ ↦ e.vanish _

end Dance

def Test.duet {L : Type} [AddCommGroup L] [Finite L]
    (T : Test p G) (l : Dance G L) : Test p G where
  val r := T.val (l.duet r)
  cost h e := T.cost h.duet (e.duet l h)

lemma Dance.Sync.fixed_iff (u : r.Sync s i) (mono : Injective i)
    (Q : Subgroup G) (a : A) :
    i a ∈ s.fixed Q ↔ a ∈ r.fixed Q :=
  ⟨fun h g hg ↦ mono ((u g a).trans (h g hg)),fun h ↦ u.map_fixed h⟩

variable [Finite G]

lemma Dance.Sync.reach_fixed (u : r.Sync s i) (Q : Subgroup G)
    (cop : Nat.Coprime (Nat.card Q) p) {b : B}
    (hb : b ∈ s.fixed Q) (zero : (p:ℕ) • b = 0)
    (pre : b ∈ i.range) :
    ∃ a ∈ r.fixed Q, i a = b := by
  change b ∈ (r.fixed Q).map i
  refine cop_mem cop ?_ (zero.symm ▸ zero_mem _ : (p:ℕ) • b ∈ _)
  obtain ⟨x,hx⟩ := pre
  exact ⟨_, r.sweep_fixed Q x, by rw [u.map_sweep,hx,s.sweep_card Q hb]⟩

lemma Dance.Sync.reach (u : r.Sync s i) (cop : Nat.Coprime (Nat.card G) p)
    (h : Pale p B) {b : B} (hb : b ∈ s.still) (pre : b ∈ i.range) :
    ∃ a ∈ r.still, i a = b :=
  u.reach_fixed ⊤ (by simpa using cop) hb (h.kills _) pre

def stillTest (cop : Nat.Coprime (Nat.card G) p) : Test p G where
  val r := logSize r.still
  cost h e :=
    have := h.fin
    logSize_sub_ses e (e.left.fixed_iff e.inj _) (fun _ hb ↦ e.right.map_fixed hb)
      (fun c hc ↦ e.right.reach cop (h.surj e.surj) hc (e.surj c))

lemma Dance.Sync.retract (u : r.Sync s i) (cop : Nat.Coprime (Nat.card G) p)
    (h : Pale p B) (mono : Injective i) :
    ∃ f : B →+ A, s.Sync r f ∧ LeftInverse f i := by
  let k : (B →+ A) →+ A →+ A :=
    { toFun := fun f ↦ f.comp i
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have v : (s.duet r).Sync (r.duet r) k := fun g f ↦ DFunLike.ext _ _ fun a ↦ by
    change r g (f (s g⁻¹ (i a))) = r g (f (i (r g⁻¹ a)))
    rw [u]
  obtain ⟨f,hf⟩ := h.left mono
  have := (h.inj mono).fin
  obtain ⟨f,h1,h2⟩ := v.reach cop (h.inj mono).duet (b := AddMonoidHom.id _)
    (duet_still.mpr (fun _ _ ↦ rfl)) ⟨f,DFunLike.ext _ _ (fun x ↦ hf x)⟩
  exact ⟨_,duet_still.mp h1,fun x ↦ DFunLike.congr_fun h2 x⟩
