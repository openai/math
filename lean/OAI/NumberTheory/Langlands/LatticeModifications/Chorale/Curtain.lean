module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Choir
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Mic
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Syllabus
import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Trial

/-!
# Pressure implies frame vow
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open CategoryTheory.Langlands

open Filter Set
open scoped _root_.Topology

open Crystal Lucent

set_option autoImplicit false

open FieldSetup MGL Glass
open Crystal.Singer

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {Z : Finset ℕ} {n : Type}
  {U : UFrame I} {r : Station I l y}
  [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {a : Audio f C P v}

lemma vow (pressure : Pressure.{u}) {m : Reservoir} (hm : Proficient.{u} m)
    (hc : Choir r a) : FrameVow r a (book m) := by
  intro Z J E V ω z fr _ _
  refine ⟨Pkt.aperture Z S.clock.Osc, ?_⟩
  intro n _ _ A B G a' b' g x y' w cat dom either t ht hdim
    T W _ e y₀ b c L M pp qq rr test u v' a₁ a₂ ha₁ ha₂ ratio hx hy

  have hx' := hx.trans interior_subset
  have hy' := hy.trans interior_subset
  obtain ⟨p₁,rfl,rfl⟩ := Pkt.of_packet ha₁ hx'
  obtain ⟨p₂,rfl,rfl⟩ := Pkt.of_packet ha₂ hy'
  have hplus : (Pkt.aperture _ _).packet (p₁.v + p₂.v) (p₁.a + p₂.a) =
      (p₁.plus p₂).pool := (p₁.plus p₂).aperture_packet
  rw [p₁.aperture_packet] at hx' ⊢
  rw [p₂.aperture_packet] at hy' ⊢
  rw [hplus]
  intro hp hq hr

  let h : Troupe r U n := ⟨A,B,G,a',b',g,cat⟩
  let s : Trial a h fr e :=
    { x := y₀
      b := b
      c := c
      z := z
      A := L
      B := M
      p₁ := p₁
      p₂ := p₂
      fast := fun j => ⟨x j, pp j, hx', hp j⟩
      slow := fun j => ⟨y' j, qq j, hy', hq j⟩
      whole := ⟨w, rr, p₁.plus_subset p₂ hx' hy', hr⟩
      test := test }
  have rehearsed : h.Rehearsed a Z := by
    refine hc.bank h ?_ hdim dom either
    obtain ⟨j, fj, ⟨r₀⟩⟩ := (s.booked.and s.full).exists
    exact ⟨_, fj r₀⟩
  obtain ⟨d,can⟩ := s.canSing rehearsed

  have hslots : Nonempty Z := Nonempty.map Prod.fst (Fintype.card_pos_iff.mp hdim)
  have hd : 0 < Fintype.card S.clock.Osc :=
    Fintype.card_pos_iff.mpr (Nonempty.map Prod.snd (Fintype.card_pos_iff.mp hdim))
  obtain ⟨t',lax,tame⟩ := hm.slack ht _ (Fintype.card Z) hd Fintype.card_pos
    (by rw [mul_comm, Fintype.card_prod])
  have lim : s.p₂.a ≤ t'.δ * s.p₁.a :=
    ratio.le.trans (mul_le_mul_of_nonneg_right lax.d.le ha₁.le)
  exact lax.pass (s.pass d pressure tame lim can)

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
