module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.Unroll
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Settle

/-! Run the parade for bourse edges. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Peak Rees Supply Lab Wall Filter

variable [Serre.Available.{0}]
variable {I : Type} {B : Machine I} {p : Lamps B}
variable {r : Roster} {S : Shape r} {x y : Pod S B}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}
variable {s : Scope μ Ω} {v : Council S B} {d : WheelDial v.st.U p}

lemma Stamp.horn {D : Type} {U : UFrame I} {d : WheelDial U p}
    {P : Register p s.R D} {x : Stamp B D s} {j : ℚ} {c : Clock} {b : Chest A d x.pack}
    (money : Wealth B) (ok : OnBook U x.pack)
    (g : b.Charged c s j (x.rates P)) :
    ∃ H ≥ 0, ∀ᶠ t in s.R.U.f, ∀ m,
      x.panel P U true t m ≤ x.panel P U false t m ∧
      b.cabin.Horn c j (s.cell m) t.1 H (x.panel P U false t m) (x.panel P U true t m) := by
  obtain ⟨H,pos,k⟩ := g.deadlines
  refine ⟨H,pos,k.mono fun t ht m => ?_⟩
  rw [Stamp.panel_eq, Stamp.panel_eq]
  exact ht m _ (s.stampYear_valid money ok t)

namespace Booth

variable (b : Booth A d x y)
variable (q : Duo x y (v.arena s.R))
variable (P : Register p s.R (v.arena s.R).Yaw)

abbrev Log := Bracket.Log q

abbrev Lien := (b.bourse Ω).Edge q (s.lease P v.st)

abbrev parade (h) : Parade (b.Lien q P h) A d where
  packet a := a.val.box
  chest a := b.chest a
  tape e := e.val
  echo {a a'} e := Classical.epsilon <| (b.chest a).cabin.Echo (b.chest a').cabin
    (wireMap v.st.U p e.val)

variable {h : ℚ}

abbrev stamp (j : Window h) (a : Log q h) : Stamp B (v.arena s.R).Yaw s :=
  ⟨a.val.box, Bracket.tag q a j⟩

abbrev bill (j : Window h) : (b.parade q P h).Invoice s where
  hi a := (stamp q j a).panel P v.st.U false
  lo a := (stamp q j a).panel P v.st.U true
  ports a := (s.spectrum P).ports (stamp q j a).upper
  map {a a'} e := (s.spectrum P).map ((stamp q j a).lift (stamp q j a') e.val)

abbrev agree (j : Window h) :
    (s.scene (b.parade q P h).loom).Iso (b.bill q P j).window where
  app a := s.unroll (g := wheel v.st.U p) (glow p a.val.box)
  natural {a a'} e := s.unroll_arrow (g := wheel v.st.U p)
    (X := glow p a.val.box) (Y := glow p a'.val.box) (e.val.map p)

variable {b q P} {c : Clock}

lemma Files.billed (g : b.Files q P c) (money : Wealth B) (j : Window h) :
    (b.bill q P j).Billed c j where
  ready a := (g h _ a.property j j.property).toReady
  horn a := Stamp.horn (P := P) (x := stamp q j a) money a.property.swarm.onBook
    (g h _ a.property j j.property)
  high {a a'} e k := Stamp.covers (u := v.st) P money (stamp q j a) (stamp q j a')
    a.property.swarm.onBook a'.property.swarm.onBook e.val (e.property.upper j) k false
  low {a a'} e k := Stamp.covers (u := v.st) P money (stamp q j a) (stamp q j a')
    a.property.swarm.onBook a'.property.swarm.onBook e.val (e.property.upper j) k true
  matches_ := by
    refine ⟨b.agree q P j, fun a => ?_⟩
    have k (b : Bool) := s.unroll_panel (g := wheel v.st.U p) (X := glow p a.val.box)
      (fun t i m => (stamp q j a).cells P b t m i)
    exact ⟨k false, k true⟩

lemma Files.performs (g : b.Files q P c) (money : Wealth B) (time : c.Valid)
    (pos : 0 < h) : (b.parade q P h).Performs s h c (b.bill q P) where
  pos := pos
  time := time
  earns e := e.property.base
  billed := g.billed money
  echoes {a a'} e := by
    have iso (a : Log q h) := (g h _ a.property h ⟨pos, le_rfl⟩).stable.iso
    exact Classical.epsilon_spec (Cabin.exists_echo (iso a) (iso a')
      (wireMap v.st.U p e.val))

lemma Files.valid [Chime] [Strike] (g : b.Files q P c) [ci : v.st.U.CI] (money : Wealth B)
    (time : c.Valid) : b.Valid q P where
  natural j k _ _ e :=
    (g.performs money time (j.property.1.trans_le j.property.2)).marches.natural e j k
  joint {h} j a :=
    Chime.joint ci (g h _ a.property j j.property).toReady
  bridges := by
    have f := s.ferry v.st.U p
    refine ⟨_, _, s.V, s.N, f.back, s.ci, inferInstance, f.exact, f.cost, ?_⟩
    intro h j
    exact (g.performs money time (j.property.1.trans_le j.property.2)).carries j

end Booth

lemma bond_of [Chime] [Strike] : Bond where
  valid := fun money => fun _ci => fun time files => files.valid money time

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
