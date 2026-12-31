module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Reading
import OAI.NumberTheory.Langlands.Stock.Step.TightStep
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PadRect
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Countably simultaneous openings for Gallery

Proof extends `Stock.Step.tight` (diagonal trick). With
`read_open`, this lets a countable witness run through passive
battery changes simultaneously.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open CategoryTheory.Langlands

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I}


open Filter

set_option autoImplicit false

variable [Serre.Available.{0}] (e : Echo U f.W)

/-- Choose annual representatives for active arrows. -/
theorem cue_surjective {X Y} (a : Mor (e.F X) (e.F Y)) :
    ∃ v, e.cue X Y v = a :=
  let ⟨_, _, h⟩ := e.step.lift (fun _ => ⊤) (Store.bank_top _)
    _ _ a (e.stock.stored.supports_top _)
  ⟨_, h⟩

include e in
/-- Simultaneous annual opening. Each request specifies a year-varying
finite family of arrows (on any objects that year). -/
theorem spread_finite [U.CI] {J : Type} [Countable J]
    (K : J → I → Type) [∀ j i, Fintype (K j i)]
    {X Y : ∀ j i, K j i → f.H} (a : ∀ j i k, f.W.arr (X j i k) (Y j i k)) :
    ∃ (B : f.A U) (_ : len (f.A U) B = 1) (_ : ∀ i, len f.H (B.rep i) = 1)
      (_ : ∃ b : I → f.K, ∀ i, f.t (b i) = B.rep i),
      ∃ v : ∀ i, IsoA (f.W.F (tUnit _)) (f.W.F (B.rep i)),
      ∀ j, ∀ᶠ i in U.f, ∀ k, ∃ g, f.W.F.map g = f.W.A.openR (v i) (a j i k) := by
  classical
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  obtain ⟨k,hk⟩ := (inferInstance : Countable J)
  let r (i) := {j // k j ≤ n i}
  let fint (i) : Fintype (r i) := Fintype.ofInjective
    (fun j => (⟨k j.val, Nat.lt_succ_of_le j.property⟩ : Fin (n i+1)))
    (fun _ _ h => Subtype.ext (hk (congrArg Fin.val h)))
  choose B v b _ hv using fun i => f.tight.spread
    (fun j : (j : r i) × K j.val i => a j.1.val i j.2)
    (Store.bank_top _) (fun _ => f.W.stored.supports_top _)

  let P := U.ranked (fun _ => f.H)
  let C := P.obj (fun i => f.t (B i)) ⟨1, .of_forall fun i =>
    ((f.scale.len_eq _).symm.trans ((f.W.len_eq _).trans (b i))).le⟩
  refine ⟨C, (e.scales.len_eq _).symm.trans
    ((e.stock.len_eq _).trans (e.step.rank_const_rep C _ b)),
    (fun i => (f.scale.len_eq _).symm.trans ((f.W.len_eq _).trans (b i))),
    ⟨B,fun _ => rfl⟩, v, fun j => ?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop (k j))] with i h
  exact fun k => hv i ⟨⟨j,h⟩,k⟩

theorem cue_opens {B X Y : f.A U} (a : ∀ i, f.W.arr (X.rep i) (Y.rep i))
    (v : ∀ i, IsoA (f.W.F (tUnit _)) (f.W.F (B.rep i)))
    (h : ∀ᶠ i in U.f, ∃ g, f.W.F.map g = f.W.A.openR (v i) (a i)) :
    let u := (U.ranked _).iso (e.F (tUnit _)) (e.F B) v
    ∃ g,
      e.F.map ((U.ranked _).map (X ⊗ₒ B) (Y ⊗ₒ B) g) =
        e.A.openR u (e.cue _ _ a) ∧
      ∀ᶠ i in U.f, f.W.F.map (g i) = f.W.A.openR (v i) (a i) := by
  classical
  let g (i) := Classical.epsilon fun m => f.W.F.map m = f.W.A.openR (v i) (a i)
  have hg : ∀ᶠ i in U.f, f.W.F.map (g i) = f.W.A.openR (v i) (a i) :=
    h.mono fun _ w => Classical.epsilon_spec w
  refine ⟨g, ?_, hg⟩
  erw [e.step.map]
  exact Eq.trans ((U.ranked _).map_congr_ae _ _ hg) (e.step.openR_map B v _ _ _).symm

/-- Simultaneous openings. Given annual representatives `a`,
get annual representatives `g` opening them:
even the annual opening formula (eventually, per entry). -/
theorem spread_reps [U.CI] {J : Type} [Countable J]
    {X Y : J → f.A U} (a : (j : J) → ∀ i, f.W.arr ((X j).rep i) ((Y j).rep i)) :
    ∃ (B : f.A U) (_ : len (f.A U) B = 1) (_ : ∀ i, len f.H (B.rep i) = 1)
      (_ : ∃ b : I → f.K, ∀ i, f.t (b i) = B.rep i), ∃ v,
      let u := (U.ranked _).iso (e.F (tUnit _)) (e.F B) v
      ∀ j, ∃ g,
        e.F.map ((U.ranked _).map (X j ⊗ₒ B) (Y j ⊗ₒ B) g) =
          e.A.openR u (e.cue _ _ (a j)) ∧
        ∀ᶠ i in U.f, f.W.F.map (g i) = f.W.A.openR (v i) (a j i) := by
  obtain ⟨B,b,c,d,v,h⟩ := spread_finite e (fun _ _ => Unit) (fun j i _ => a j i)
  exact ⟨B,b,c,d,v,fun j => cue_opens e (a j) v ((h j).mono fun _ t => t ())⟩

theorem spread_core [U.CI] {J : Type} [Countable J]
    {X Y : J → f.A U} (a : (j : J) → Mor (e.F (X j)) (e.F (Y j))) :
    ∃ (B : f.A U) (_ : len (f.A U) B = 1) (_ : ∀ i, len f.H (B.rep i) = 1)
      (_ : ∃ b : I → f.K, ∀ i, f.t (b i) = B.rep i), ∃ v,
      let u := (U.ranked _).iso (e.F (tUnit _)) (e.F B) v
      ∀ j, ∃ g, e.F.map ((U.ranked _).map (X j ⊗ₒ B) (Y j ⊗ₒ B) g) =
        e.A.openR u (a j) := by
  choose g hg using fun j => cue_surjective e (a j)
  obtain ⟨B,b,c,d,v,h⟩ := spread_reps e (X := X) (Y := Y) g
  refine ⟨B,b,c,d,v,fun j => ?_⟩
  obtain ⟨m, hm, _⟩ := h j
  rw [← hg]
  exact ⟨m,hm⟩

theorem spread_annual [U.CI] {J : Type} [Countable J]
    {X Y : J → f.A U} (a : (j : J) → Mor (e.F (X j)) (e.F (Y j))) :
    ∃ (B : f.A U) (_ : len (f.A U) B = 1) (_ : ∀ i, len f.H (B.rep i) = 1), ∃ v,
      let u := (U.ranked _).iso (e.F (tUnit _)) (e.F B) v
      ∀ j, ∃ g, e.F.map ((U.ranked _).map (X j ⊗ₒ B) (Y j ⊗ₒ B) g) =
        e.A.openR u (a j) := by
  obtain ⟨B,b,c,_,h⟩ := spread_core e a
  exact ⟨B,b,c,h⟩

theorem spread_side [U.CI] {J : Type} [Countable J]
    {X Y : J → f.A U} (a : (j : J) → Mor (e.F (X j)) (e.F (Y j))) :
    ∃ (B : f.A U) (_ : len (f.A U) B = 1) (u : IsoA (e.F (tUnit _)) (e.F B)),
      ∀ j, ∃ g, e.F.map g = e.A.openR u (a j) := by
  obtain ⟨B,b,_,v,h⟩ := spread_annual e a
  exact ⟨B,b,(U.ranked _).iso _ _ v,fun j => let ⟨_,m⟩ := h j; ⟨_,m⟩⟩

theorem openings [U.CI] {J : Type} [Countable J]
    {X Y : J → f.A U} (a : (j : J) → IsoA (e.F (X j)) (e.F (Y j))) :
    ∃ (B : f.A U) (_ : len (f.A U) B = 1) (u : IsoA (e.F (tUnit _)) (e.F B)),
      ∀ j, ∃ g : IsoA (X j ⊗ₒ B) (Y j ⊗ₒ B), e.F.map g.hom = e.A.openR u (a j).hom := by
  obtain ⟨B,b,u,h⟩ := spread_side e (fun j => (a j).hom)
  refine ⟨B,b,u,fun j => ?_⟩
  obtain ⟨g,hg⟩ := h j
  have h : g.IsIso := by
    apply e.scales.faithful_one.of_map_isIso
    rw [hg]
    exact ((e.A.addIso u _).symm.trans ((a j).trans (e.A.addIso u _))).hom_isIso
  exact ⟨h.iso,hg⟩

section

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F)
  {B X Y b : N} (u : IsoA (F (tUnit _)) (F B))

/-- Include the exposing battery in a wire reading **with spectator**,
using the active identification; keep the spectator. -/
def exposed {L : C} (r : IsoA (F (X ⊗ₒ b)) L) : IsoA (F ((X ⊗ₒ B) ⊗ₒ b)) L :=
  (A.wrIso (A.addIso u X).symm b).trans r

omit [Serre.Available] in
/-- Given wire readings (with spectator b), a comparison acting by α
whiskered with b, and an opening g of α, the comparison on the exposed
readings (again with spectator b) acts by the explicit g tensored with b. -/
theorem theta {α : Mor (F X) (F Y)} {g : Mor (X ⊗ₒ B) (Y ⊗ₒ B)}
    {L R : C} {r : IsoA (F (X ⊗ₒ b)) L} {s : IsoA (F (Y ⊗ₒ b)) R} {a : Mor L R}
    (q : r.hom ≫ₐ a = A.wr α b ≫ₐ s.hom)
    (h : F.map g = A.openR u α) :
    (exposed A u r).hom ≫ₐ a = F.map (g ▷ₐ b) ≫ₐ (exposed A u s).hom := by
  rw [← A.wr_passive, h]
  simp [exposed, Active.openR, q]
  rw [← Mor.seq_assoc, ← A.wr_seq, ← Mor.seq_assoc, ← A.wr_seq]
  simp
end

lemma reads_passive {X Y B : f.A U} (a : Mor X Y)
    (u : IsoA (e.F (tUnit _)) (e.F B))
    {g : Mor (X ⊗ₒ B) (Y ⊗ₒ B)}
    (h : e.F.map g = e.A.openR u (e.F.map a)) :
    g = a ▷ₐ B :=
  e.scales.faithful_one (h.trans (e.A.openR_passive u a))

omit [Serre.Available] in
lemma pad_preserves {S : Ac} [Tensor S] [Abel S] [TensorExact S]
    {X Y X' Y' : S} {a : Mor X X'} {b : Mor Y Y'}
    {W : Sb (X ⊗ₒ Y)} {V : Sb (X' ⊗ₒ Y')}
    (h : (a ⊗ₐ b).push W ≤ V) (B C : S) :
    ((B ◁ₐ a) ⊗ₐ (b ▷ₐ C)).push (padR C (padL B W)) ≤ padR C (padL B V) := by
  rw [← padR_push, ← padL_push]
  exact Mor.push_mono _ (AF.sub_mono _ (Mor.pull_mono _ (AF.sub_mono _ h)))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
