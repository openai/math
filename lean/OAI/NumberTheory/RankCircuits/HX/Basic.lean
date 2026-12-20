/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Wire
public import OAI.NumberTheory.RankCircuits.HX.Obs
public import Mathlib.Algebra.Group.Subgroup.Map

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA HX
set_option synthInstance.maxSize 4096

structure HX (G : Scale) (kx : Sig G := ordinarySig G) where
  Pin : Obs G → kx.Wire → Type 1
  [group : ∀ s A, AddCommGroup (Pin s A)]
  Zone : kx.Wire → Type 1
  repr : ∀ {A} (s : Obs G), Zone A → AddSubgroup (Pin s A)
  length : ∀ {A}, Zone A → G.R

  act : ∀ {s A B}, (kx.Arr A B) → Pin s A → Pin s B
  act_add {s A B} (f : kx.Arr A B) (x y : Pin s A) :
    act f (x + y) = act f x + act f y
  act_id {s A} (x : Pin s A) :
    act (Knobs.id A) x = x
  act_comp {s A B D} (g : kx.Arr B D) (f : kx.Arr A B) (x : Pin s A) :
    act (g.comp f) x = act g (act f x)
  act_add_map {s A B} (f g : kx.Arr A B) (x : Pin s A) :
    act (f + g) x = act f x + act g x

  -- Detection at the finest observation; length detects equality for inclusions
  ext {A} (U V : Zone A) : repr ⊤ U = repr ⊤ V → U = V
  length_mono {A} (U V : Zone A) :
    repr ⊤ U ≤ repr ⊤ V → length U ≤ length V
  detect {A} (s) (U V : Zone A) :
    repr ⊤ U ≤ repr ⊤ V →
    (repr s V ≤ repr s U ↔ s.Vanish (length V - length U))

  botZone : ∀ A, Zone A
  imageZone : ∀ {A B}, Zone A → (kx.Arr A B) → Zone B
  cutZone : ∀ {A B}, Zone A → (kx.Arr A B) → Zone A
  prodZone : ∀ {A B}, Zone A → Zone B → Zone (Knobs.prod A B)

  repr_bot (A s) : repr s (botZone A) = ⊥
  repr_image {A B} (U : Zone A) (f : kx.Arr A B) {s} (y : Pin s B) :
    y ∈ repr s (imageZone U f) ↔ ∃ x ∈ repr s U, act f x = y
  repr_cut {A B} (U : Zone A) (f : kx.Arr A B) {s} (x : Pin s A) :
    x ∈ repr s (cutZone U f) ↔ x ∈ repr s U ∧ act f x = 0
  repr_prod {A B} (U : Zone A) (V : Zone B) {s} (z : Pin s (Knobs.prod A B)) :
    z ∈ repr s (prodZone U V) ↔
      act (Knobs.fst A B) z ∈ repr s U ∧ act (Knobs.snd A B) z ∈ repr s V

  rank_length {A B} (U : Zone A) (f : kx.Arr A B) :
    length (cutZone U f) + length (imageZone U f) = length U

  -- Legality for all operations, including selection of preimages
  pinSpace : Obs G → Space.{2}
  zoneSpace : Space.{2}
  [pinLaw : ∀ s A, Law (Pin s A) (pinSpace s)]
  [zoneLaw : ∀ A, Law (Zone A) zoneSpace]
  [pinAll : ∀ s A, AllLegal (Pin s A)]
  [zoneAll : ∀ A, AllLegal (Zone A)]

  legal_zero (s) : Legal (fun A => (0 : Pin s A))
  legal_add (s) : Legal (fun A (x y : Pin s A) => x + y)
  legal_act (s) : Legal (@act s)
  legal_length : Legal (@length)
  legal_botZone : Legal botZone
  legal_imageZone : Legal (@imageZone)
  legal_cutZone : Legal (@cutZone)
  legal_prodZone : Legal (@prodZone)
  lift_image {s} {I : Probe} {A B : I → kx.Wire} {U : ∀ i, Zone (A i)}
      {f : ∀ i, kx.Arr (A i) (B i)} {y : ∀ i, Pin s (B i)} :
    Legal A → Legal B → Legal U → Legal f → Legal y →
    (∀ i, y i ∈ repr s (imageZone (U i) (f i))) →
    ∃ x : ∀ i, Pin s (A i), Legal x ∧ ∀ i, x i ∈ repr s (U i) ∧ act (f i) (x i) = y i

  -- Moderate-arity products
  tuple : ∀ {s : Obs G} {I : NSA.Obj.{0}} [s.q.Small I] {A : I → kx.Wire},
    (∀ i, Pin s (A i)) → Pin s (Knobs.pi A)
  piZone : ∀ {I : NSA.Obj.{0}} [G.Small I] {A : I → kx.Wire},
    (∀ i, Zone (A i)) → Zone (Knobs.pi A)
  legal_tuple (s) : Legal (@tuple s)
  legal_piZone : Legal (@piZone)
  tuple_eval {s : Obs G} {I : NSA.Obj.{0}} [s.q.Small I] {A : I → kx.Wire} (h : Legal A)
      {x : ∀ i, Pin s (A i)} (hx : Legal x) (i : I) :
    act (Knobs.eval A i) (tuple x) = x i
  tuple_ext {s : Obs G} {I : NSA.Obj.{0}} [s.q.Small I] {A : I → kx.Wire} (h : Legal A)
      (x y : Pin s (Knobs.pi A)) :
    (∀ i, act (Knobs.eval A i) x = act (Knobs.eval A i) y) → x = y
  repr_pi {s : Obs G} {I : NSA.Obj.{0}} [s.q.Small I] [G.Small I] {A : I → kx.Wire}
      (h : Legal A) {U : ∀ i, Zone (A i)} (hU : Legal U)
      (x : Pin s (Knobs.pi A)) :
    x ∈ repr s (piZone U) ↔ ∀ i, act (Knobs.eval A i) x ∈ repr s (U i)

  -- Optional richer families over arbitrary internal domains, for sparse optimization.
  rplot : ∀ {I : NSA.Obj.{3}} {A : I → kx.Wire}, (∀ i, Zone (A i)) → Prop := fun _ => True

namespace HX

attribute [instance] group pinLaw zoneLaw pinAll zoneAll
attribute [legal] legal_zero legal_add legal_act legal_length
  legal_botZone legal_imageZone legal_cutZone legal_prodZone legal_tuple legal_piZone

end HX
end OAI.NumberTheory.RankCircuits
