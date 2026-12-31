module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.AmbiTune

/-!
# Reading a turned scene

Blockwise hop; shown stickers can follow. As for Ambi,
this gives price relief across orientations without needing sales
in the flipped direction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Campaign
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

namespace Piece

variable (w) (s : w.Face)

def hop (x : (w.sheet s).Strings) : (w.sheet w.base).Strings :=
  fun i => Rise.hop (s i.1) (w.restrict s i.1 x) (w.legal i.1) i.2

lemma hop_eq (x) : w.hop s (w.strings s x) = w.strings w.base x :=
  funext fun i => congrFun (Rise.hop_eq (w.legal i.1) (s i.1) (x i.1)) i.2

lemma hop_smul (x : (w.sheet s).Strings) (j : (l.roster w.Slot).JAll) :
    w.hop s (j • x) = j • w.hop s x :=
  funext fun i => congrFun (Rise.hop_smul (w.legal i.1) (s i.1)
    (w.restrict s i.1 x) (fun k => j ⟨i.1, k⟩)) i.2

lemma hop_ball (c) :
    ∀ᶠ r in atTop, ∀ x y, y ∈ (w.sheet s).ball x r →
      w.hop s y ∈ (w.sheet w.base).ball (w.hop s x) c := by
  filter_upwards [eventually_all.mpr fun b => Rise.hop_ball (w.legal b) (s b) c]
    with r hr x y hy i
  exact hr i.1 (w.restrict s i.1 x) (w.restrict s i.1 y)
    (fun k => hy ⟨i.1, k⟩) i.2

open Roam

section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : House K}

/-- Persists upon restriction and obtainable around every door. -/
private def Secure (p : Door A → Prop) : Prop :=
  (∀ e f, p e → p (e.more f)) ∧
  ∀ e : Door A, Around e.obj (fun f => p (e.more f))

private lemma together {ι : Type} [Fintype ι] (p : ι → Door A → Prop)
    (s : ∀ i, Secure (p i)) :
    Around A (fun e => ∀ i, p i e) := by
  suffices ∀ u : Finset ι, Around A (fun e => ∀ i ∈ u, p i e) from
    (this .univ).mono (fun _ h i => h i (Finset.mem_univ _))
  intro u
  induction u using Finset.cons_induction with
  | empty => exact Around.single (by simp)
  | cons i u _ ih =>
    refine ih.bind fun e he => ((s i).2 e).mono ?_
    intro f hf j hj
    rcases Finset.mem_cons.mp hj with rfl | hj
    · exact hf
    · exact (s j).1 e f (he j hj)

end

section

variable {R : Roster} {Q Q' : Shape R} {L : FieldOver R.toGround}
  {A : House L.K} {C : Scene Q L} {D : Scene Q' L}

private def peek (x : C.Tune (L.perf A)) (z : A →ₐ[L.K] L.K) :=
  (x.map (L.eval z)).toFramed.strings

private lemma peek_map (x : C.Tune (L.perf A)) (e : Door A) (z) :
    peek (x.map (L.mapPerf e.res)) z = peek x (z.comp e.res) := by
  rw [peek, peek, ← Scene.Tune.map_comp, FieldOver.eval_mapPerf]

variable (hop : C.Strings → D.Strings)

private def Hopped (x : C.Tune (L.perf A)) (e : Door A) :=
  ∃ y : D.Tune (L.perf e.obj), ∀ z : e.obj →ₐ[L.K] L.K,
    hop (peek x (z.comp e.res)) = peek y z

private lemma hopped_more (x : C.Tune (L.perf A)) (e : Door A) (f : Door e.obj) :
    Hopped hop x (e.more f) ↔
      ∃ y : D.Tune (L.perf f.obj), ∀ z : f.obj →ₐ[L.K] L.K,
        hop (peek x ((z.comp f.res).comp e.res)) = peek y z :=
  Iff.rfl

private lemma secure_hopped (h : ∀ {A : House L.K} x, Around A (Hopped hop x))
    (x : C.Tune (L.perf A)) :
    Secure (Hopped hop x) := by
  constructor
  · rintro e f ⟨y, hy⟩
    rw [hopped_more]
    exact ⟨y.map (L.mapPerf f.res), fun z =>
      (hy (z.comp f.res)).trans (peek_map y f z).symm⟩
  · intro e
    refine (h (x.map (L.mapPerf e.res))).mono ?_
    rintro f ⟨y, hy⟩
    rw [hopped_more]
    exact ⟨y, fun z => (congrArg hop (peek_map x e _)).symm.trans (hy z)⟩

end

variable {w} {A : House l.field.K}

/-- Work around the houses, using exchange on a new block and
restricting the earlier tunes. -/
lemma tunes (sol : Exchange.LocalSolve) {d : Stamp w} (fit : d.Fits w.tags)
    (x : (w.sheet s).Tune (l.field.perf A)) :
    Around A fun e => ∃ y : (w.sheet w.base).Tune (l.field.perf e.obj),
      ∀ z : e.obj →ₐ[l.field.K] l.field.K,
        w.hop s (x.map (l.field.eval (z.comp e.res))).toFramed.strings =
          (y.map (l.field.eval z)).toFramed.strings := by
  let t (b) : (w.page s b).Tune (l.field.perf A) :=
    fun k => x ⟨b, k⟩
  let g b : (w.page s b).Strings → (w.page w.base b).Strings :=
    fun z => Rise.hop (s b) z (w.legal b)
  have sec (b) : Secure (Hopped (g b) (t b)) := by
    refine secure_hopped (g b) ?_ (t b)
    intro A x
    exact Rise.tunes (D := d.diadem b) (w.legal b) (s b) sol (d.opens b) (fit b) x
  refine (together _ sec).mono fun e he => ?_
  choose y hy using he
  exact ⟨fun i => y i.1 i.2, fun z => funext fun i => congrFun (hy i.1 z) i.2⟩

def turn (s : w.Face) (h : w.Label w.base) : w.Label s :=
  fun b x => h b (w.hop s x)

variable {h : w.Label w.base}

lemma turn_eq (b x) : turn s h b (w.strings s x) = h b (w.strings w.base x) := by
  rw [turn, hop_eq]

lemma turn_shown (sol : Exchange.LocalSolve) {d : Stamp w} (fit : d.Fits w.tags)
    (shown : h.Shown) : (turn s h).Shown := by
  intro A x
  apply clear
  apply (tunes s sol fit x).mono
  rintro e ⟨y, hy⟩
  unfold turn
  simp_rw [hy]
  exact shown _ y

variable [Sampling.RippleAPI.{0}]

lemma turn_regular (shown : (turn s h).Shown)
    (regular : ∃ c, h.Regular (w.sheet w.base).ball c) :
    ∃ r, (turn s h).Regular (w.sheet s).ball r := by
  obtain ⟨c, hr⟩ := regular
  obtain ⟨r, hop⟩ := (w.hop_ball s c).exists
  have p : ∀ t ≥ r, (turn s h).Plateau (w.sheet s).ball t :=
    fun _ ge a x y hy => hr.plateau _ le_rfl a _ _
      (hop x y ((w.sheet s).antitone_ball _ ge hy))
  refine ⟨r, ?_, ?_, fun _ => hr.printed _, p, shown.patterned (p _ le_rfl)⟩
  · exact hr.bounded.imp fun _ hc _ _ => hc _ _
  · intro a j x
    rw [turn, turn, hr.natural, hop_smul]

lemma oriented (sol : Exchange.LocalSolve) {d : Stamp w} (fit : d.Fits w.tags)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (post : V →ₗ[ℝ] w.Label w.base)
    (shown : ∀ g, (post g).Shown)
    (regular : ∀ g, ∃ c, (post g).Regular (w.sheet w.base).ball c)
    (e : V)
    (spark : ∀ b x, post e b (w.strings w.base x) = (w.lens s).V (w.strings s x))
    (g : V) :
    (∃ c, (w.lens s).Steady c) ∧
    ∃ k : w.Label s,
      (∃ c, k.Regular (w.sheet s).ball c) ∧
      (w.lens s).Trap k ∧
      ∀ b x, k b (w.strings s x) = post g b (w.strings w.base x) := by
  have sh g := turn_shown s sol fit (shown g)
  have reg g := turn_regular s (sh g) (regular g)
  have eq b x : (w.lens s).V x = turn s (post e) b x := by
    obtain ⟨_, rfl⟩ := w.strings_surjective s x
    rw [turn_eq, spark]
  refine ⟨?_, _, reg g, Lens.trap ?_, turn_eq s⟩
  · let b := w.setting.plaques.diagram Classical.ofNonempty
    obtain ⟨r, hr⟩ := reg e
    refine ⟨r, zero_le_one, hr.bounded.imp (fun _ hc x => ?_), fun x y hy => ?_⟩
    · rw [eq b]; exact hc b x
    · rw [eq b, eq b]
      exact hr.plateau _ le_rfl b x y hy
  · intro b x r hr vg
    have sub : (fun y => turn s (post g) b y - (w.lens s).V y) =
        turn s (post (g-e)) b := by
      funext y
      rw [eq b, map_sub]
      rfl
    rw [sub]
    exact Sampling.RippleAPI.ballot.{0} ((sh _).legible _) x hr vg

end Piece
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
