module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Block
import OAI.NumberTheory.Langlands.StringDiagramTactic

import OAI.CategoryTheory.Langlands.TensorBiadditivity
import Mathlib.Tactic.Abel

/-!
# Triangular tests

One separated carrier test: mixed wires fall in diagonal (passive)
or lower (linear in carrier) blocks, hence the whole price reduces to
one pencil and a constant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {α ι κ : Type}

namespace Palet
variable {G : Palet N C}

section
variable {X Y Z : N}
variable {A : G.Cut X} {B : G.Cut Z} {g : Mor X Z}

theorem cost_noise (h : G.Leads A g B) (f : Mor X Z) :
    G.cost A (f + g) B = G.cost A f B := by
  have u (p q r : Mor X Z) (hr : G.Leads A r B) (e : p = q+r) :
      G.map p A ⊔ B ≤ G.map q A ⊔ B := by
    subst p
    exact sup_le (Leads.add le_sup_left (hr.mono le_rfl le_sup_right)) le_sup_right
  rw [cost, cost, le_antisymm (u _ _ _ h rfl) (u _ _ _ h.neg (by abel))]

theorem cost_tri {p : Mor X X} {q : Mor Z Z} (hp : G.Leads A p A) (hq : G.Leads B q B)
    (f d e : Mor X Z) (d0 : f ≫ₐ q = d) (e1 : p ≫ₐ f = e) (lower : p ≫ₐ d = 0) :
    G.cost A f B = G.cost A d B + G.cost A e B +
      G.cost (A ⊓ G.comap d B) (f - d - e) (G.map e A ⊔ B) := by

  let K := A ⊓ G.comap d B
  let L := G.map e A ⊔ B
  have ea : G.comap f B ≤ G.comap d B := (G.map_le d).mp <| by
    rw [← d0, map_seq]
    exact (G.map_mono _ ((G.map_le f).mpr le_rfl)).trans hq
  have s : G.cost A f B = G.cost A d B + G.cost K f B := by
    simp only [cost_comap, K, inf_assoc, inf_eq_right.mpr ea]; abel
  have el : G.map e A ≤ G.map f K := by
    rw [← e1, map_seq]
    apply G.map_mono f
    apply le_inf hp
    rw [← map_le, ← map_seq, lower]
    exact leads_zero
  have t : G.cost K f B = G.cost A e B + G.cost K f L := by
    simp only [cost, L, ← sup_assoc, sup_eq_left.mpr el]
    abel
  rw [s, t, add_assoc]
  congr 2
  have u : G.Leads K d B := (G.map_le d).mpr inf_le_right
  have v : G.Leads K e L := (G.map_mono e inf_le_left).trans le_sup_left
  rw [← cost_noise ((u.mono le_rfl le_sup_right).add v).neg f]
  congr 1
  abel

variable (G)

theorem cost_tri_wr {p : Mor X X} {q : Mor Z Z} (hp : G.Leads A p A) (hq : G.Leads B q B)
    (d e : Mor X Z) (r : Mor (X ⊗ₒ Y) Z) (x : Spigot Y) (hx : G.rank x.carrier = 1)
    (f : Mor (X ⊗ₒ x.carrier) (Z ⊗ₒ x.carrier))
    (d0 : f ≫ₐ q ▷ₐ _ = d ▷ₐ _) (e1 : p ▷ₐ _ ≫ₐ f = e ▷ₐ _)

    (lower : p ▷ₐ x.carrier ≫ₐ d ▷ₐ _ = 0)
    (lin : f - d ▷ₐ _ - e ▷ₐ _ = plug x.val r) :
    G.cost (G.wr A _) f (G.wr B _) = G.cost A d B + G.cost A e B +
      G.fee x (A ⊓ G.comap d B) r (G.map e A ⊔ B) := by
  rw [cost_tri (hp.wr _) (hq.wr _) f _ _ d0 e1 lower, lin, cost_wr, cost_wr, hx]
  simp only [mul_one, fee, wr_inf, wr_sup, comap_wr, map_wr]

end

end Palet

namespace Mirror
open Palet

variable {Y : N}

/-- A family, depending on one carrier. -/
abbrev Bank (Y X Z : N) := ∀ x : Spigot Y, Mor (X ⊗ₒ x.carrier) (Z ⊗ₒ x.carrier)

namespace Bank

open CategoryTheory.Langlands

section
variable {X Z U : N}

/-- One entry according to input and output bool labels. -/
def Paints (f : Bank Y X Z) : Bool → Bool → Prop
  | false, true => ∃ r, ∀ x, f x = plug x.val r
  | true, false => ∀ x, f x = 0
  | false, false | true, true => ∃ d, ∀ x, f x = d ▷ₐ _

variable {a b c : Bool}

theorem straight (d : Mor X Z) :
    Paints (Y := Y) (fun _ => d ▷ₐ _) a a := by cases a <;> exact ⟨d, fun _ => rfl⟩

theorem nil : Paints (fun _ => 0 : Bank Y X Z) a b := by
  cases a <;> cases b <;> simp only [Paints]
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp [plug]⟩

  · exact fun _ => trivial
  · exact ⟨0, by simp⟩

theorem Paints.sub {f g : Bank Y X Z} (hf : Paints f a b) (hg : Paints g a b) :
    Paints (fun x => f x - g x) a b := by
  cases a <;> cases b <;> simp only [Paints] at *
  case true.false => simp [hf,hg]
  all_goals
    obtain ⟨d, hd⟩ := hf
    obtain ⟨e, he⟩ := hg
    exact ⟨d-e, by intro x; rw [hd,he]; simp [plug,sub_tMap,Mor.seq_sub]⟩

theorem pre (f : Mor X Z) (x : Spigot Y) (g : Mor (Z ⊗ₒ Y) U) :
    f ▷ₐ _ ≫ₐ plug x.val g = plug x.val (f ▷ₐ Y ≫ₐ g) := by unfold plug; strings

theorem post (g : Mor Z U) (x : Spigot Y) (f : Mor (X ⊗ₒ Y) Z) :
    plug x.val f ≫ₐ g ▷ₐ _ = plug x.val (f ≫ₐ g) := by unfold plug; strings

theorem Paints.seq {f : Bank Y X Z} {g : Bank Y Z U} (hf : Paints f a b) (hg : Paints g b c)
    (ab : a ≤ b) (bc : b ≤ c) :
    Paints (fun x => f x ≫ₐ g x) a c := by
  cases a <;> cases b <;> cases c <;> try contradiction
  all_goals
    simp only [Paints] at *
    obtain ⟨d, hd⟩ := hf
    obtain ⟨e, he⟩ := hg
    simp only [hd,he,pre,post,← wr_seq]
    exact ⟨_, fun x => rfl⟩

def mask (a : Bool) (X : N) : Mor X X := if a then aid X else 0

theorem Paints.components {f : Bank Y X Z} (hf : Paints f a b) :
    ∃ (d e : Mor X Z) (r : Mor (X ⊗ₒ Y) Z),
      mask a X ≫ₐ d = 0 ∧
      (∀ x, f x ≫ₐ mask (!b) Z ▷ₐ _ = d ▷ₐ _) ∧
      (∀ x, mask a X ▷ₐ _ ≫ₐ f x = e ▷ₐ _) ∧
      (∀ x, f x - d ▷ₐ _ - e ▷ₐ _ = plug x.val r) := by
  cases a <;> cases b <;> simp only [Paints] at hf
  · obtain ⟨d,h⟩ := hf; exact ⟨d,0,0, by simp [h,mask,plug]⟩
  · obtain ⟨r,h⟩ := hf; exact ⟨0,0,r, by simp [h,mask]⟩
  · exact ⟨0,0,0, by simp [hf,plug]⟩
  · obtain ⟨e,h⟩ := hf; exact ⟨0,e,0, by simp [h,mask,plug]⟩

end

variable [Finite ι] [Finite κ] {X : ι → N} {Z : κ → N}

abbrev bx (X : ι → N) (U : N) := bipro X ⊗ₒ U
abbrev bi (X : ι → N) (U : N) (i) := bipro.incl X i ▷ₐ U
abbrev bj (X : ι → N) (U : N) (i) := bipro.proj X i ▷ₐ U

variable {U V : N}

theorem glue (r : ∀ j i, Mor (X i ⊗ₒ Y) (Z j)) :
    ∃ R : Mor (bx X Y) (bipro Z), ∀ j i, bi X Y i ≫ₐ R ≫ₐ bipro.proj Z j = r j i := by
  let F := tRight Y
  refine ⟨(F.biproIso X).hom ≫ₐ bipro.matrix r, fun j i => ?_⟩
  change F.map (bipro.incl X i) ≫ₐ _ = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc, AF.incl_biproIso_hom, ← bipro.entry, bipro.entry_matrix]

def get (f : Mor (bx X U) (bx Z V)) (j i) := bi X U i ≫ₐ f ≫ₐ bj Z V j

theorem get_ext {f g : Mor (bx X U) (bx Z V)} (h : ∀ j i, get f j i = get g j i) :
    f = g :=
  ((tRight V).mapBipro (biproData Z)).ext_in fun j =>
    ((tRight U).mapBipro (biproData X)).ext_out fun i => h j i

theorem get_pad (f : Mor (bipro X) (bipro Z)) (j i) :
    get (f ▷ₐ U) j i = bipro.entry f j i ▷ₐ U := by
  simp only [get, bi, bj, ← wr_seq, bipro.entry]

theorem get_plug (r : Mor (bx X Y) (bipro Z)) (x : Spigot Y) (j i) :
    get (plug x.val r) j i = plug x.val (bi X Y i ≫ₐ r ≫ₐ bipro.proj Z j) := by
  simp only [get, bi, bj, post, pre]

theorem get_add (f g : Mor (bx X U) (bx Z V)) (j i) :
    get (f+g) j i = get f j i + get g j i := by rw [get, Mor.add_seq, Mor.seq_add]; rfl

theorem get_pre (f : Mor (bx X U) (bx Z V)) (p : ∀ i, Mor (X i) (X i)) (j i) :
    get (bipro.map p ▷ₐ _ ≫ₐ f) j i = p i ▷ₐ _ ≫ₐ get f j i := by
  rw [get, Mor.seq_assoc, ← Mor.seq_assoc, bi, ← wr_seq, bipro.incl_map, wr_seq, Mor.seq_assoc]
  rfl

theorem get_post (f : Mor (bx X U) (bx Z V)) (p : ∀ j, Mor (Z j) (Z j)) (j i) :
    get (f ≫ₐ bipro.map p ▷ₐ _) j i = get f j i ≫ₐ p j ▷ₐ _ := by
  rw [get, Mor.seq_assoc, bj, ← wr_seq, bipro.map_proj, wr_seq, get]
  simp only [bj, Mor.seq_assoc]

variable (G : Palet N C)
variable (A : ∀ i, G.Cut (X i)) (B : ∀ j, G.Cut (Z j))

theorem mask_leads (a : ι → Bool) :
    G.Leads (G.block A) (bipro.map (fun i => mask (a i) (X i))) (G.block A) := by
  apply (G.block_piled A).src.mpr
  intro i
  change G.Leads _ (bipro.incl X i ≫ₐ _) _
  rw [bipro.incl_map]
  refine Leads.seq ?_ ((G.block_piled A).incl i)
  unfold mask; split
  · exact leads_aid
  · exact leads_zero

def price (f : ∀ j i, Bank Y (X i) (Z j)) (x : Spigot Y) :=
  G.charge (fun i => G.wr (A i) _) (fun j i => f j i x) (fun j => G.wr (B j) _)

theorem cheaper (f : ∀ j i, Bank Y (X i) (Z j)) (a : ι → Bool) (b : κ → Bool)
    (hf : ∀ j i, Paints (f j i) (a i) (b j))
    {x y : Spigot Y} (h : G.Beats x y) :
    price G A B f y ≤ price G A B f x := by
  choose d e r h0 h1 h2 h3 using fun j i => (hf j i).components
  obtain ⟨R,hR⟩ := glue r
  let D := bipro.matrix d
  let E := bipro.matrix e
  let A₀ := G.block A
  let B₀ := G.block B
  have price_eq (z : Spigot Y) (hz : G.rank z.carrier = 1) :
      price G A B f z = G.cost A₀ D B₀ + G.cost A₀ E B₀ +
        G.fee z (A₀ ⊓ G.comap D B₀) R (G.map E A₀ ⊔ B₀) := by
    let T := plug z.val R + E ▷ₐ _ + D ▷ₐ _
    have ts : get T = fun j i => f j i z := by
      ext1 j; ext1 i
      simp only [T,E,D,get_add,get_pad,get_plug,bipro.entry_matrix,hR]
      rw [← h3]; abel
    have cst :=
      ((G.block_piled A).wr _).cost ((G.block_piled B).wr _) T
    change _ = G.charge _ (get T) _ at cst
    rw [ts] at cst
    rw [price, ← cst]
    apply G.cost_tri_wr (mask_leads G A a) (mask_leads G B (fun j => !(b j))) D E R z hz
    · apply get_ext; intro j i
      rw [get_post, ts, get_pad, show D = bipro.matrix _ from rfl, bipro.entry_matrix]
      exact h1 j i z
    · apply get_ext; intro j i
      rw [get_pre, ts, get_pad, show E = bipro.matrix _ from rfl, bipro.entry_matrix]
      exact h2 j i z
    · rw [← wr_seq]
      have dd : bipro.map (fun i => mask (a i) (X i)) ≫ₐ D = 0 := by
        apply bipro.ext; intro j i
        simpa [D] using h0 j i
      rw [dd, zero_tMap]
    · unfold T; abel
  rw [price_eq y h.rank', price_eq x h.rank]
  gcongr
  exact h.le ..

end Bank
end Mirror

end OAI.NumberTheory.Langlands.LatticeModifications
