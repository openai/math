module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rendezvous
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Branch

/-!
# Collecting capsule replies over a branch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Emission
open PIT


open Filter Supply

variable {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}

private theorem sew {X : I → Type} {Y : J → Type}
    (x₀ : ∀ i, X i) (y₀ : ∀ j, Y j)
    {R : (i : I) → X i → Prop}
    {S : (j : J) → Y j → Prop}
    {T : (i : I) → X i → (∀ j, Y j) → Prop}
    (congr : ∀ i x (y y' : ∀ j, Y j), T i x y →
      (∀ᶠ j in (b.over i).f, y j = y' j) → T i x y')
    (h : ∀ᶠ i in U.f, ∃ x y, R i x ∧ (∀ᶠ j in (b.over i).f, S j (y j)) ∧ T i x y) :
    ∃ (x : ∀ i, X i) (y : ∀ j, Y j),
      (∀ᶠ i in U.f, R i (x i)) ∧ (∀ᶠ j in V.f, S j (y j)) ∧ (∀ᶠ i in U.f, T i (x i) y) := by
  classical
  let P (i : I) (z : X i × (∀ j, Y j)) :=
    R i z.1 ∧ (∀ᶠ j in (b.over i).f, S j (z.2 j)) ∧ T i z.1 z.2
  let z (i : I) := if c : ∃ w, P i w then c.choose else (x₀ i, y₀)

  have g : ∀ᶠ i in U.f, P i (z i) := by
    filter_upwards [h] with i hi
    obtain ⟨x,y,h⟩ := hi
    have c : ∃ w, P i w := ⟨⟨x,y⟩,h⟩
    simpa only [z,dite_eq_left c] using c.choose_spec
  refine ⟨fun i => (z i).1,fun j => (z (b.base j)).2 j,g.mono fun _ a => a.1,?_,?_⟩
  · apply b.eventually_iff.mpr
    filter_upwards [g] with i a
    filter_upwards [a.2.1,b.back i] with j hj e
    rw [e]; exact hj
  · filter_upwards [g] with i a
    exact congr _ _ _ _ a.2.2 ((b.back i).mono fun j e => by rw [e])


namespace Calendar

variable {K : Ac.{0}} [Tensor K] {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T}
variable [Serre.Available.{0}]
variable (c : Calendar x b y) (m : S.Records) (n : T.Records) (F : Face)

/-- Single-channel coupon acceptance rules. -/
abbrev Rule (x : Years K S) (m : S.Records) :=
  ∀ i, ℕ → ButtonPass ((x.machine m).R i)

@[instance_reducible]
def make (P : Blueprint) {m : S.Records} (allow : Rule x m) : Forge (x.machine m) where
  n := P.n
  x := P.x
  mark := P.mark
  allow i k _ := allow i k

def Carries (P : Blueprint) (a : Rule x m) (d : Rule y n) :=
  ∀ᶠ i in U.f, ∀ h, Capsule.MintChip ((c.day i).foot (m i) n h).grade P
    ((make P a).admits (.any _) i) ((make P d).admits (.any _)) (m.kit i) F

abbrev ready (x : Years K S) (m : S.Records) (U : UFrame I) (F : Face)
    (p : Forge (x.machine m)) :=
  p.Ready (m.station U F) (.any _) (fun i => (x i).rolesTest)

variable {c m n F}
variable [PairMintLaw] {P : Blueprint} {a : Rule x m} {d : Rule y n}
variable {box : (make P a).Box}

omit [Serre.Available.{0}] [PairMintLaw] in
private theorem pulled {A : I → Tokens} {K : I → Kit} {r : Roles I}
    (b : U.Branch V) (u : Usage U K F r A) :
    Usage V (K ∘ b.base) F (r ∘ b.base) (A ∘ b.base) := by
  obtain ⟨⟨f,t,w⟩,⟨g,s,v⟩⟩ := u.spare
  exact ⟨⟨b.tendsto.eventually u.valid,b.tendsto.eventually u.fits⟩,
    b.tendsto.eventually u.regular,b.tendsto.eventually u.roles,
    ⟨⟨f,t,b.tendsto.eventually w⟩,⟨g,s,b.tendsto.eventually v⟩⟩⟩

private def blank (p : Forge (y.machine n)) : p.Box :=
  fun _ => { k := 0
             foot := ∅
             word := fun _ => ∅
             spark := fun _ _ => ⟨tUnit _,0⟩
             anchor := ∅
             aux := tUnit _ }

/-- Collect a matched pair of capsule replies to a ready capsule box. -/
theorem Match.capsules (hc : c.Match m n) (st : c.Stable)
    (cb : c.Carries m n F P a d) (bx : ready x m U F _ box) :
    ∃ (l : (make P a).Box) (r : (make P d).Box),
      ready x m U F _ l ∧ ready y n V F _ r ∧
      (∀ᶠ i in U.f, l.k i = box.k i ∧ l.foot i = box.foot i) ∧
      (∀ᶠ j in V.f, r.k j = box.k (b.base j) ∧ r.foot j = box.foot (b.base j)) ∧
      (∀ᶠ i in U.f, ∀ h, Grid.Matched ((c.day i).foot (m i) n h).grade
        ((l i).frame ()) (fun j => (r j).frame ())) := by
  have kits : ∀ᶠ j in V.f, m.kit (b.base j) ≤ n.kit j :=
    hc.tray.mono fun j t => (congrArg Tray.kit t).ge
  let R i (l : Capsule ((x.machine m).R i) P.n Unit) :=
    l.k = box.k i ∧ l.foot = box.foot i ∧
      (make P a).Loaded (m.station U F) (.any _) l
  let S j (r : Capsule ((y.machine n).R j) P.n Unit) :=
    r.k = box.k (b.base j) ∧ r.foot = box.foot (b.base j) ∧
      (make P d).Loaded (n.station V F) (.any _) r
  let T i (l : Capsule ((x.machine m).R i) P.n Unit) (r : (make P d).Box) :=
    ∀ h, Grid.Matched ((c.day i).foot (m i) n h).grade
      (l.frame ()) (fun j => (r j).frame ())
  have congr : ∀ i l r r', T i l r → (∀ᶠ j in (b.over i).f, r j = r' j) → T i l r' := by
    intro i l r r' z eq h
    obtain ⟨p,t,u⟩ := z h
    refine ⟨p,t,?_⟩
    filter_upwards [u,eq] with _ e g
    rwa [← g]
  have claim : ∀ᶠ i in U.f, ∃ l r, R i l ∧ (∀ᶠ j in (b.over i).f, S j (r j)) ∧ T i l r := by
    filter_upwards [st.changes,hc.accepts,b.eventually_iff.mp kits,cb,bx.loaded]
      with i ch h kit cp ld
    have coins : MintAux ((c.day i).foot (m i) n h).lens := by
      intro t tpos
      obtain ⟨w,f,g⟩ := ch.coins (t:ℚ)⁻¹ (by positivity)
      refine ⟨_,_,⟨((c.day i).foot (m i) n h).src.cross w⟩, ?_, ?_⟩
      · change (x i).rank _ = _
        simpa using f
      · filter_upwards [g] with j a
        change (y j).rank _ = _
        simpa using a
    rw [Forge.loaded_iff_packed] at ld
    obtain ⟨l,r,⟨k,foot,v⟩,u,g⟩ := PairMintLaw.pair (F' := F) (K' := n.kit)
      (fun _ => id) (fun _ => rfl) (by filter_upwards [kit,b.back i] with _ z e; rwa [e] at z)
      coins (cp h) ld
    refine ⟨l,r,⟨k,foot,(Forge.loaded_iff_packed ..).mpr v⟩,?_,fun _ => g ()⟩
    filter_upwards [u,b.back i] with j u e
    exact ⟨by rw [e];exact u.1,by rw [e];exact u.2.1,(Forge.loaded_iff_packed ..).mpr u.2.2⟩
  obtain ⟨l,r,rl,sr,g⟩ := sew (b := b) box (blank (make P d))
    (R := R) (S := S) (T := T) congr claim
  · have test : ∀ᶠ j in V.f, (x (b.base j)).rolesTest ⊆ (y j).rolesTest := by
      apply b.eventually_iff.mpr
      filter_upwards [st.changes] with i u
      filter_upwards [b.back i,u.test] with j e z
      rwa [e]

    exact ⟨l,r,
      ⟨bx.usage.mono (rl.mono fun _ p => p.2.1.le),
       bx.grows.congr' (rl.mono fun _ p => p.1.symm),rl.mono fun _ p => p.2.2⟩,
      ⟨((pulled b bx.usage).enlarge kits (fun _ => id) test).mono (sr.mono fun _ p => p.2.1.le),
       (bx.grows.comp b.tendsto).congr' (sr.mono fun _ p => p.1.symm),sr.mono fun _ p => p.2.2⟩,
      rl.mono fun _ p => ⟨p.1,p.2.1⟩,
      sr.mono fun _ p => ⟨p.1,p.2.1⟩,g⟩

end Calendar
end Emission

end OAI.NumberTheory.Langlands.LatticeModifications
