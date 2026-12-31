module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Aerial
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast.Live

/-!
# Feeding labels from the fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

set_option autoImplicit false

open WeilDegree _root_.NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {v : FinPlace F}

open Label Broadcast _root_.Filter

structure Rig (A : Station v E) (k C : ℕ) where
  x : Aerial A
  s : Stack x.ι v.p.val A.U x.J x.avoid k C

namespace Rig

variable {A : Station v E} {k C : ℕ} (R : Rig A k C)

theorem of_le (n) : LField.of R.x.ι ≤ (R.s.K n).toLField :=
  (R.x.ι.of_le_envelope _).trans (R.s.contains n)

theorem close {n t : ℕ} (le : t ≤ k+1+C*n) {x y}
    (eq : R.x.send (R.s.K n) x = R.x.send (R.s.K n) y) :
    A.script.near t x y :=
  A.fades.anti le (R.x.ι.mem_of_proj_eq _ (R.s.contains n) eq)

def base : Base where
  K := R.s.K 0
  v := (R.s.K 0).visible R.x.α
  excl := R.s.excl

theorem prime : R.base.p = v.p := LField.p_visible ..

def net : Net A.script A.jump A.rate k R.base where
  c := R.x.send R.base.K
  H := A.C * (R.base.factor : ℝ) ^ A.β
  valid := FinPlace.decomp_ne_top _ (R.x.cyclo.trans R.s.pad)
  speed := A.speed_rate
  rate := A.rate_one
  nn := mul_nonneg A.nn (by positivity)
  close := R.close (by omega)
  local_w := R.x.sq.decomp _ _
  stable z i hi := by
    have e : A.script.w^z = v.loc.galMap ((LocalWeil.toGalois _ A.w)^z) := by rw [map_zpow]; rfl
    rw [e]
    exact stable A.normal _ _ hi

theorem surj (h : Wide A.w) : Function.Surjective R.net.c :=
  R.base.K.surjective_proj.comp (R.x.surj h)

def field (n : ℕ) : FieldAt R.base where
  K := R.s.K n
  v := (R.s.K n).visible R.x.α
  le := R.s.mono (Nat.zero_le n)
  res_v := GField.below_visible _ _ (R.s.K 0) _

variable {n : ℕ}

theorem valid (b : Budget (R.s.K n) n) : (R.field n).Valid n where
  log_degree := b.log_degree
  log_rd := b.log_rd
  unram := R.s.unram n
  tame := by
    rw [R.prime]
    exact fun h ↦ (R.s.prime n).ker (R.field n).le v.p.property
      (h.trans (Subgroup.card_dvd_of_le inf_le_right))

def feed (b : Budget (R.s.K n) n) : Feed R.net (R.field n) n (C*n) where
  f := R.x.send (R.s.K n)
  valid := R.valid b
  res := R.x.res_send _
  lift := R.x.lift (R.of_le 0) (R.field n).le
  close := R.close (by omega)
  tiny := R.x.tiny_mem _
  down hi := by
    have i := (R.field n).v.res_inertia (R.field n).le hi
    have e : (R.field n).v.below (R.field n).le = R.base.v := (R.field n).res_v
    rw [e] at i
    exact FinPlace.inertia_le_decomp _ _ i
  contains := R.x.contains R.s.pad (R.of_le 0) (R.field n).le
  shifts := R.x.shifts _
  charge j w good small ran := R.x.charge (R.of_le n) R.s.avoids (R.s.unram n) w good
    (by rwa [R.prime] at small) ran

end Rig

theorem feedstock [PNT.DiscBound] (A : Station v E) :
    Feedstock A.script A.jump A.rate (Wide A.w) := by
  intro k C
  obtain ⟨x⟩ := aerial A
  obtain ⟨s⟩ := stack x.ι A.fades x.J x.avoid k C
  let R : Rig A k C := ⟨x,s⟩
  refine ⟨_,R.net,R.surj,?_⟩
  have le (n : ℕ) : n ≤ 2^n := (Nat.lt_two_pow_self).le
  filter_upwards [R.s.budget,(tendsto_atTop_mono le tendsto_id).eventually R.s.budget]
    with n b b'
  exact ⟨_,_,R.feed b,R.feed b',R.s.mono (le n),
    GField.below_visible _ _ (R.s.K n) _,R.x.res_send _⟩

theorem service [PNT.DiscBound] {perm : Permit} (label : Admits perm) : Service perm :=
  fun A ↦ ⟨(feedstock A).live label,fun h ↦ (feedstock A).liveTwo label (A.jump_pos h) h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
