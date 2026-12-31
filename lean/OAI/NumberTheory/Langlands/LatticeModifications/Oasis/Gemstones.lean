module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Empire
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.RubyMist

/-!
# Acquiring and activating gem kettles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open ArithmeticShtukas.UV
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}


namespace Dial

omit [GenericKit] [VelocityKit] [Serre.Available]
variable {p : Nat.Primes} {l : S.Scope p} {g : Dial l a}

private lemma sound {A : Face} {j} (slots : A.slots = {j}) (c : A) {z} (hz : 0 ≤ z) :
    Bay.Sound (⟨c,z⟩ : Bay A) := by
  refine ⟨c.property,?_,hz⟩
  have m : c.val.1 ∈ A.slots := Finset.mem_image.mpr ⟨_,c.property,rfl⟩
  rw [slots,Finset.mem_singleton] at m
  rw [← m] at slots
  exact slots

lemma Open.lanes {t} (h : g.Open D t) :
    Ruby.Lane g g.pair.x g.bayX ∧ Ruby.Lane g g.pair.y g.bayY := by
  have z : 0 ≤ g.hi * g.j := mul_nonneg
    (le_trans (D.horizon_pos _ _ h.pos).le h.horizon)
    (by exact_mod_cast h.aperture.le)
  exact ⟨⟨sound h.twin.left _ z,Finset.subset_union_left,h.twin.left,le_rfl⟩,
    ⟨sound h.twin.right _ z,Finset.subset_union_right,h.twin.right,le_rfl⟩⟩

lemma Approval.ruby {T t} (h : g.Approval D U T t) {d : g.b.Invoice (venues T)}
    (v : d.Valid U) :
    (g.rubyX d).Valid g U ∧ (g.rubyY d).Valid g U := by
  exact ⟨⟨v.reads.left v.nears,rfl,Rat.cast_pos.mp v.fits.left.1,Rat.cast_lt.mp v.fits.left.2⟩,
    ⟨v.reads.right (h.sync.mono fun _ a => a.2) v.nears,rfl,
      Rat.cast_pos.mp v.fits.right.1,Rat.cast_lt.mp v.fits.right.2⟩⟩

lemma Approval.foreign {T t} (h : g.Approval D U T t) (d : g.b.Invoice (venues T))
    {r} (hz : D.horizon r g.K g.σ ≤ g.hi)
    (v : Banner.Plaint.Valid (b := {g.b with root := r}) ⟨d.port,d.plaint.q,d.c⟩ U) :
    (g.rubyX d).Warm D g U ∧ (g.rubyY d).Warm D g U :=
  ⟨⟨⟨_,hz,v.reads.left v.nears⟩,rfl,Rat.cast_pos.mp v.fits.left.1,Rat.cast_lt.mp v.fits.left.2⟩,
    ⟨⟨_,hz,v.reads.right (h.sync.mono fun _ a => a.2) v.nears⟩,rfl,
      Rat.cast_pos.mp v.fits.right.1,Rat.cast_lt.mp v.fits.right.2⟩⟩

end Dial

section
variable {j : ℕ} {axis} (σ : Bay axis)

omit [Serre.Available] in
private lemma same_ray
    (d e : Ruby (venues x.T) j) (q : d.q = e.q) (b : d.f.blot = e.f.blot)
    (c : ∀ᶠ i in U.f, d.f.center i = e.f.center i)
    {r : Radian (R.plate.film.years W)}
    (h : Ruby.Wins R.tag x σ d r) : Ruby.Wins R.tag x σ e r where
  toOK := h.toOK
  cents := h.cents.trans (by rw [Ruby.rent,Ruby.rent,q,b])
  pre wide mark k wax := by
    apply h.pre wide mark k
    filter_upwards [x.d.epoch.eventually_iff.mp c,wax] with i same pass
    intro n
    filter_upwards [same,pass n] with v same good
    rw [b,same,q]
    exact good

private lemma smooth
    (gate : Gate D R g) (lic : x.Licensed D R.ask g) (run : Running U W)
    (lane : Ruby.Lane g j σ) :
    ∃ m : Chart R.plate x W j,
      (∀ d, Ruby.Warm D d g U → Ruby.Wins R.tag x σ d (m d)) ∧ Smooth m := by
  let Y := Radian (R.plate.film.years W)
  have : Nonempty Y := ⟨⟨fun _ => ⟨fun _ _ _ _ => ⊤, fun _ _ _ _ => True⟩,0,0,0⟩⟩
  let ok (d : Ruby (venues x.T) j) (y : Y) := Ruby.Wins R.tag x σ d y
  refine ⟨fun d => Classical.epsilon (ok d), ?_, ?_⟩
  · intro d v
    exact Classical.epsilon_spec (v.wins gate.hw.lights lic lane run)
  intro d e q b c
  apply congrArg
  funext y
  exact propext ⟨same_ray σ d e q b c,
    same_ray σ e d q.symm b.symm (c.mono fun _ h => h.symm)⟩

end


section

variable (gate : Gate D R g) (lic : x.Licensed D R.ask g) (run : Running U W)
include gate lic run

lemma gem : ∃ m : Gem R x g W, m.Valid := by
  obtain ⟨sx,sy⟩ := lic.pass.approval.lanes
  obtain ⟨l,x,ax⟩ := smooth _ gate lic run sx
  obtain ⟨r,y,ay⟩ := smooth _ gate lic run sy
  have p := lic.pass.approval.toOpen
  exact ⟨⟨l,r⟩,fun d v => x d (v.warm p),fun d v => y d (v.warm p),ax,ay⟩

variable (can : CanCook R x g W)
include can

private lemma spiced
    {m : Gem R x g W} {ok : g.b.Invoice (venues x.T) → Prop}
    (h : ∀ d, ok d →
      (g.rubyX d).Warm D g U ∧ (g.rubyY d).Warm D g U ∧
      Ruby.Wins R.tag x g.bayX (g.rubyX d) (m.left (g.rubyX d)) ∧
      Ruby.Wins R.tag x g.bayY (g.rubyY d) (m.right (g.rubyY d))) :
    m.kettle.Spicy ok ∧ m.kettle.Fresh ok := by
  have p := lic.pass.approval
  obtain ⟨lx,ly⟩ := p.lanes
  have sx : Side g g.pair.fx := .inr (.inl rfl)
  have sy : Side g g.pair.fy := .inr (.inr rfl)
  rw [Kettle.Spicy,Kettle.Fresh,← forall_and]
  intro d
  rw [← forall_and]
  intro v
  obtain ⟨dx,dy,wx,wy⟩ := h d v
  obtain ⟨_,_,cx⟩ := can _ sx lx.sound _ wx.toOK
  obtain ⟨_,_,cy⟩ := can _ sy ly.sound _ wy.toOK
  exact ⟨⟨cooked_spice cx,cooked_spice cy⟩, rosy gate lic run sx lx dx wx cx,
    rosy gate lic run sy ly dy wy cy⟩

lemma kettle {m : Gem R x g W} (h : m.Valid) :
    m.kettle.Spicy (fun d => d.Valid U) ∧ m.kettle.Fresh (fun d => d.Valid U) := by
  have p := lic.pass.approval
  refine spiced gate lic run can fun d v => ?_
  obtain ⟨x,y⟩ := p.ruby v
  exact ⟨x.warm p.toOpen,y.warm p.toOpen,h.1 _ x,h.2 _ y⟩

lemma kettle_of_warm {ok : g.b.Invoice (venues x.T) → Prop}
    (h : ∀ d, ok d → (g.rubyX d).Warm D g U ∧ (g.rubyY d).Warm D g U) :
    ∃ y : Kettle R x g W, y.Spicy ok ∧ y.Fresh ok := by
  obtain ⟨sx,sy⟩ := lic.pass.approval.lanes
  obtain ⟨l,x',_⟩ := smooth _ gate lic run sx
  obtain ⟨r,y',_⟩ := smooth _ gate lic run sy
  refine ⟨_,spiced gate lic run can (m := ⟨l,r⟩) ?_⟩
  intro d v
  obtain ⟨u,w⟩ := h d v
  exact ⟨u,w,x' _ u,y' _ w⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
