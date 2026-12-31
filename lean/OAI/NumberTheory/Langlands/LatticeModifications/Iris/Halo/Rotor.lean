module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Hall
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Unequal-battery Hall ticket

Rotor and parameter cover, adapting the argument in `../../Gadget/Star` to pulses
between batteries of different sizes.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo

open CategoryTheory.Langlands
open Palet Gadget
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C) {X Y Z : N}

def batch (f : Mor (X ⊗ₒ Y) Z) {E} (A : G.c.Cut (X ⊗ₒ E)) (S : G.c.Cut Y) :=
  G.c.map (castAlong f E) (G.rect A S)

def blocked (B : G.c.Cut Z) (f : Mor (X ⊗ₒ Y) Z)
    {D H} (p : Mor D (Y ⊗ₒ H)) :=
  G.c.comap (plug p f) (G.c.wr B H)

private theorem pad (r : G.Ready) (S : G.c.Cut Y) {k : ℝ} (hk : 0 < k) :
    ∃ F, G.c.rank F = k ∧ ∃ P, ∃ p : Mor P (Y ⊗ₒ F), G.c.map p ⊤ = G.c.wr S F := by
  obtain ⟨R,hR⟩ := r.ranks k hk
  obtain ⟨R',P,hR',p,hp⟩ := r.covers (G.c.wr S R)
  refine ⟨R ⊗ₒ R',by rw [G.c.isRank.tensor, hR, hR'.rank, mul_one],
    P,p ≫ₐ (tAssoc ..).hom,?_⟩
  rw [Palet.map_seq,hp,(G.c.assoc_wr_wr ..).eq]

private theorem charge {E F P} {S : G.c.Cut Y} {p : Mor P (Y ⊗ₒ F)}
    (hp : G.c.map p ⊤ = G.c.wr S F) (f : Mor (X ⊗ₒ Y) Z)
    (A : G.c.Cut (X ⊗ₒ E)) (B : G.c.Cut Z) :
    G.c.rank F * gap (batch G f A S) (G.c.wr B E) =
    G.c.cost (G.c.wr A P) (castAlong (plug p f) E) (G.c.wr (G.c.wr B F) E) := by
  have h := (G.c.assoc_wr_wr B E F).seq ((G.c.wl_wr B (tBraid E F).hom_isIso).seq
    (G.c.assoc_wr_wr B F E).inv)
  have e : castAlong (plug p f) E =
      ((X ⊗ₒ E) ◁ₐ p ≫ₐ (tAssoc ..).inv ≫ₐ castAlong f E ▷ₐ F) ≫ₐ
      (tAssoc ..).hom ≫ₐ Z ◁ₐ (tBraid E F).hom ≫ₐ (tAssoc ..).inv := by
    unfold castAlong plug
    strings
  rw [e,h.cost_post,cost_seq,G.wr_eq A,map_rect,hp,map_aid,
    (G.assoc_wr ..).inv.cost_pre,cost_wr,gap_eq,mul_comm]
  rfl

theorem rotor [SemiRotorKit.{0,0}] (r : G.Ready)
    (S : G.c.Cut Y) {k : ℝ} (hk : 0 < k) :
    ∃ D H, ∃ q : Mor D (Y ⊗ₒ H),
      G.c.rank D = 1 ∧ G.c.rank H = k ∧ G.c.map q ⊤ ≤ G.c.wr S H ∧
      ∀ {X Z} (A : G.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z)
        {ε : ℝ}, 0 < ε → ∃ E, ∃ U : G.c.Cut (X ⊗ₒ E), G.c.rank E = 1 ∧ U ≤ G.c.wr A E ∧
          gap (G.c.wr A E) U + k * gap (batch G f U S) (G.c.wr B E) ≤
            gap (G.c.wr A D) (blocked G B f q) + ε := by
  obtain ⟨F,hF,P,p,hp⟩ := pad G r S hk
  obtain ⟨x,hx⟩ := r.rotors P
  let q := x.val ≫ₐ p ▷ₐ x.carrier ≫ₐ (tAssoc ..).hom
  refine ⟨_,_,q,hx.rank,by rw [G.c.isRank.tensor,hF,hx.rank,mul_one],?_,?_⟩
  · unfold q
    rw [Palet.map_seq,Palet.map_seq]
    apply le_trans (G.c.map_mono _ (G.c.map_mono _
      (show _ ≤ G.c.wr (X := P) ⊤ x.carrier by rw [wr_top]; exact le_top)))
    rw [map_wr,hp,(G.c.assoc_wr_wr ..).eq]
  intro X Z A f B ε he
  obtain ⟨E,U,V,hE,hU,hV,h,h'⟩ := G.rotor_hall r.ranks hx A (plug p f) (G.c.wr B F) he
  refine ⟨E,U,hE,hU,?_⟩
  have i : gap (G.c.wr A E) U = G.c.size A - G.c.size U := by
    rw [gap, inf_eq_right.mpr hU, ←mul_one (G.c.size A), ←hE, ←size_wr]
    rfl
  have j : gap (G.c.wr A _) (blocked G B f q) = G.c.fee x A (plug p f) (G.c.wr B F) := by
    have e : plug q f = plug x.val (plug p f) ≫ₐ (tAssoc ..).hom := by
      unfold plug q
      strings
    rw [fee, ←(G.c.assoc_wr_wr ..).cost_post, ←e,cost_comap]
    rfl
  rw [←hF,charge G hp,j,i]
  apply le_trans (add_le_add le_rfl _) h'
  rw [cost,size_wr,hE,mul_one]
  exact sub_le_sub (G.c.size_mono (sup_le h hV)) le_rfl

/-- Distinct contributions to an intersection test. -/
theorem contributions {α : Type*} [Lattice α] [OrderTop α] [Ranked α]
    {J : Type*} (s : Finset J) (C T : J → α) (V : α)
    (le : ∀ i, C i ≤ V) (cross : ∀ i j, i ≠ j → C i ≤ T j) :
    ∑ i ∈ s, gap (C i) (T i) ≤ gap V (s.inf T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gap_nonneg V ⊤
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.inf_insert]
    apply (add_le_add (gap_mono_left (show C i ≤ V ⊓ s.inf T from le_inf (le i)
      (Finset.le_inf fun j hj => cross _ _ (by rintro rfl; contradiction))) _) ih).trans
    unfold gap
    rw [inf_assoc,inf_comm (T i)]
    exact le_of_eq (by abel)

variable {J : Type} [Fintype J]

private theorem widens (B : J → G.c.Cut Z) (p : J → Mor Y Z) (E) :
    G.c.wr (Finset.univ.inf fun i => G.c.comap (p i) (B i)) E =
      Finset.univ.inf fun i => G.c.comap (p i ▷ₐ E) (G.c.wr (B i) E) := by
  classical
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty,Finset.inf_empty,wr_top]
  | insert i s h ih => rw [Finset.inf_insert,Finset.inf_insert,wr_inf,ih,comap_wr]

private theorem face {Y' Z'} (f : Mor (X ⊗ₒ Y) Z) (g : Mor (X ⊗ₒ Y') Z')
    (p : Mor Y Y') (q : Mor Z Z') (e : f ≫ₐ q = X ◁ₐ p ≫ₐ g)
    {E} (A : G.c.Cut (X ⊗ₒ E)) (S : G.c.Cut Y) :
    G.c.map (q ▷ₐ E) (batch G f A S) = batch G g A (G.c.map p S) := by
  have i : castAlong f E ≫ₐ q ▷ₐ E =
      (X ⊗ₒ E) ◁ₐ p ≫ₐ castAlong g E := by
    trans castAlong (f ≫ₐ q) E
    · unfold castAlong plug
      strings
    · rw [e]
      unfold castAlong plug
      strings
  rw [batch, ←Palet.map_seq, i, Palet.map_seq,map_rect,map_aid,batch]

private theorem turn {Y' Z'} (f : Mor (X ⊗ₒ Y) Z) (g : Mor (X ⊗ₒ Y') Z')
    (p : Mor Y Y') (q : Mor Z Z') (e : f ≫ₐ q = X ◁ₐ p ≫ₐ g)
    {D H} (v : Mor D (Y ⊗ₒ H)) :
    plug v f ≫ₐ q ▷ₐ H = plug (v ≫ₐ p ▷ₐ H) g := by
  trans plug v (f ≫ₐ q)
  · unfold plug; strings
  · rw [e]; unfold plug; strings


private theorem bundled {Y' Z'} (f : Mor (X ⊗ₒ Y) Z) (g : Mor (X ⊗ₒ Y') Z')
    (p : J → Mor Y Y') (q : J → Mor Z Z') (e : ∀ i, f ≫ₐ q i = X ◁ₐ p i ≫ₐ g)
    (incl : J → Mor Y' Y) (diag : ∀ i, incl i ≫ₐ p i = aid _)
    (off : ∀ i j, i ≠ j → incl i ≫ₐ p j = 0)
    {E} (A : G.c.Cut (X ⊗ₒ E)) (S : J → G.c.Cut Y') (B : J → G.c.Cut Z') :
    ∑ i, gap (batch G g A (S i)) (G.c.wr (B i) E) ≤
      gap (batch G f A (Finset.univ.inf fun i => G.c.comap (p i) (S i)))
        (G.c.wr (Finset.univ.inf fun i => G.c.comap (q i) (B i)) E) := by
  rw [widens]
  have zero : ∀ i j, i ≠ j → G.c.map (p j) (G.c.map (incl i) (S i)) = ⊥ := by
    intro i j h
    rw [←Palet.map_seq,off i j h]
    simp [Palet.map]
  refine le_trans ?_ (contributions _ (fun i => batch G f A (G.c.map (incl i) (S i)))
    _ _ ?_ ?_)
  · apply Finset.sum_le_sum
    intro i _
    have gc (V : G.c.Cut _) : gap V (G.c.comap (q i ▷ₐ E) (G.c.wr (B i) E)) =
        gap (G.c.map (q i ▷ₐ E) V) (G.c.wr (B i) E) := (Mor.gap_gc ..).symm
    rw [gc,face G _ _ _ _ (e i),←Palet.map_seq,diag,map_aid]
  · intro i
    apply G.c.map_mono _ (G.rect_mono le_rfl (Finset.le_inf _))
    intro j _
    rw [←map_le]
    by_cases h : i = j
    · subst j
      rw [←Palet.map_seq,diag,map_aid]
    · rw [zero i j h]
      exact bot_le
  · intro i j h
    rw [←map_le,face G _ _ _ _ (e j),zero i j h,batch,rect_bot,Palet.map_bot]
    exact bot_le

theorem many [SemiRotorKit.{0,0}] (r : G.Ready)
    (S : J → G.c.Cut Y) {k : ℝ} (hk : 0 < k) :
    ∃ D H, ∃ q : J → Mor D (Y ⊗ₒ H),
      G.c.rank D = 1 ∧ G.c.rank H = k ∧ (∀ i, G.c.map (q i) ⊤ ≤ G.c.wr (S i) H) ∧
      ∀ {X Z} (A : G.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : J → G.c.Cut Z)
        {ε : ℝ}, 0 < ε → ∃ E, ∃ U : G.c.Cut (X ⊗ₒ E), G.c.rank E = 1 ∧ U ≤ G.c.wr A E ∧
          gap (G.c.wr A E) U + k * ∑ i, gap (batch G f U (S i)) (G.c.wr (B i) E) ≤
            gap (G.c.wr A D) (Finset.univ.inf fun i => blocked G (B i) f (q i)) + ε := by
  let p := bipro.proj (fun _ : J => Y)
  obtain ⟨D,H,v,hD,hH,h,go⟩ := rotor G r
    (Finset.univ.inf fun i => G.c.comap (p i) (S i)) hk
  refine ⟨D,H,fun i => v ≫ₐ p i ▷ₐ H,hD,hH,?_,?_⟩
  · intro i
    rw [Palet.map_seq,map_le]
    rw [widens] at h
    exact h.trans (Finset.inf_le (Finset.mem_univ i))
  intro X Z A f B ε he
  let q := bipro.proj (fun _ : J => Z)
  let g := bipro.lift (fun i => X ◁ₐ p i ≫ₐ f)
  have e (i) : g ≫ₐ q i = X ◁ₐ p i ≫ₐ f := bipro.lift_proj ..
  obtain ⟨E,U,hE,hu,hU⟩ := go A g (Finset.univ.inf fun i => G.c.comap (q i) (B i)) he
  refine ⟨E,U,hE,hu,(add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (bundled G g f p q e (bipro.incl _) (bipro.incl_proj _) (fun _ _ => bipro.incl_proj_ne _) U S B)
    hk.le)).trans (hU.trans (add_le_add (gap_anti_right ?_ _) le_rfl))⟩
  unfold blocked
  rw [←map_le,widens]
  apply Finset.le_inf
  intro i hi
  rw [←map_le,←Palet.map_seq,turn _ _ _ _ (e i),map_le]
  exact Finset.inf_le hi

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
