module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Pleat
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Socket

/-!
# From raw slot flags to a booth

We assume payload and grid arrows already have small toll on the
base lattice, and transported levels are clear there. Dress the
pointer family and a split version at the root; use the pointer
energy theorem on the dressed HN flags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

open scoped Ac

open Walk ArithmeticIntersections Arith NFlag Pleat

namespace Split

open scoped Classical
variable {D : Ac} [Abel D] {Y R : Type} [Fintype Y] [Finite R]
  {W : D} {n : ℕ}
  (F : NFlag n (Sb (copies (Y × R) W)))

omit [Abel D] in
theorem shutter_sum : ∑ y : Y, shutter (R:=R) W y = aid _ := by
  refine bipro.ext_in fun i => ?_
  rw [Mor.sum_seq, Mor.aid_seq, Finset.sum_eq_single i.1]
  · simp [shutter,bipro.map_proj]
  · intro y _ hy
    simp [shutter,bipro.map_proj,Ne.symm hy]
  · simp

def level (i : ℕ) :=
  Finset.univ.sup fun y : Y => (shutter _ y).push (F.ge i)

theorem fits (i) (y : Y) : (shutter _ y).push (F.ge i) ≤ level F i :=
  Finset.le_sup (f := fun y => (shutter _ y).push (F.ge i)) (Finset.mem_univ y)

theorem low (i) : F.ge i ≤ level F i := by
  intro x hx
  rw [← Mor.aid_apply x, ← shutter_sum, Mor.sum_apply]
  exact Sb.sum_mem _ fun y _ => fits F i y ⟨x,hx,rfl⟩

def split : NFlag n (Sb (copies (Y × R) W)) where
  ge := level F
  anti _ _ h := Finset.sup_mono_fun fun _ _ => Mor.push_mono _ (F.anti h)
  at_zero := top_unique ((F.at_zero).ge.trans (low F 0))
  at_end := by simp [level]

theorem fw : Loss (aid _) F (split F) 0 :=
  fun i => Mor.sends_aid_iff.mpr (low F i)

theorem bw {c} (h : ∀ y, Loss (shutter _ y) F F c) :
    Loss (aid _) (split F) F c := fun i =>
  Mor.sends_aid_iff.mpr (Finset.sup_le fun y _ => Mor.sends_iff_push.mp (h y i))

abbrev across (a : Y → Mor W W) : Mor (copies (Y × R) W) (copies (Y × R) W) :=
  bipro.map fun j => a j.1

theorem loss (a : Y → Mor W W) {c}
    (h : ∀ y, ∃ b, b y = a y ∧ Loss (across b) F F c) :
    Loss (across a) (split F) (split F) c := by
  intro i
  rw [Mor.sends_iff_pull]
  change level _ _ ≤ _
  refine Finset.sup_le fun y _ => ?_
  obtain ⟨b,e,h⟩ := h y
  have eq : shutter _ y ≫ₐ across (R:=R) a = across b ≫ₐ shutter _ y := by
    refine bipro.ext_in fun j => ?_
    simp only [across, shutter, Mor.seq_assoc,bipro.map_proj,bipro.map_proj_seq]
    by_cases t : j.1 = y <;> simp [t,e]
  rw [← Mor.push_le_iff,← Mor.seq_push,eq,Mor.seq_push]
  exact (Mor.push_mono _ (Mor.sends_iff_push.mp (h i))).trans (fits F i y)

end Split

variable {A : Arith} [Compatible A]
  {Λ Δ Y R J : Type} [CommRing Λ] [Ring Δ] [Fintype Y] [Finite R]
  (r : A.Radix) (s : Sets Λ Δ Y J) (H : Harness A.N A.G Δ)

/-- Base lattice containing the commuting payloads integrally, with
hole-free neutral dress levels for transported flags. -/
structure Cabin (X : A.N) (L : Form (copies (Y × R) (H.f X))) : Prop where
  spread : Spread L
  clear {n} (F : NFlag n (Sb (copies (Y × R) X))) (i) :
    Clear L ((F.array H.f).ge i)
  grid (M) : L.Integral L (Grid.op (act s H X) M)
  hit (j) : Toll r.v L L (step s H X j) 1

def wind (t : Y → Λˣ) (X : A.N) := Grid.shift (R:=R) (act s H X) t

namespace Cabin

variable {r s H} {X : A.N} {L : Form (copies (Y × R) (H.f X))}
  (c : Cabin r s H X L)

open scoped Classical
include c

theorem across (a : Y → Λ) :
    L.Integral L (Split.across (fun y => act s H X (a y))) := by
  let M : Matrix (Y×R) (Y×R) Λ := Matrix.of fun i j => if i=j then a i.1 else 0
  convert c.grid M using 1
  refine bipro.ext fun i j => ?_
  by_cases h : i=j <;> simp [h,M,Grid.op,Split.across]
  exact bipro.entry_map_ne _ h

variable [A.Complete]
  {n B w gap m p u : ℕ} {b : Catalog Λ Y R}
  {F : ℕ → NFlag n (Sb (copies (Y × R) (H.f X)))}
  {Z : NFlag n (Sb (copies R (H.f X)))}
  (roll : Roll s H B gap m p u w b X F Z)
  (t : Y → Λˣ)

include roll

theorem pointer (wk : Grid.Works B gap m p u t b) :
    PointerData m p B (wind s H t X).sub usualRank
      (fun i => (fan (F i) r.weight c.spread).state) := by
  have cl (i) : Clear L ((Z.replicate Y).ge i) := by
    obtain ⟨Z₀,rfl⟩ := roll.clear
    rw [← array_replicate]; exact c.clear _ _
  apply wk roll.pos
  · intro i _ h
    obtain ⟨f,g⟩ := roll.edge i h
    exact ⟨fan_loss _ _ _ _ (Toll.id le_rfl) f (by simp),
      fan_loss _ _ _ _ (Toll.id le_rfl) g (by simp)⟩
  · intro i _ h
    have l := roll.leaf i h
    obtain ⟨f,g⟩ := fan_compare _ r.weight c.spread cl l.forward l.backward
    exact ⟨Z,fun a => fan_loss _ _ _ _ (Toll.zero.mpr (c.across fun _ => a)) (l.invH a) (by simp),
      l.invZ,l.lower,f,g,
      fun j => fan_loss _ _ _ _ (Toll.zero.mpr (c.grid _)) (l.gate j) (by simp)⟩

theorem across_split (a : Y → Λ) :
    let L' := modify r.v L (Split.split (F 1))
    L'.Integral L' (Split.across (fun y => act s H X (a y))) := by
  intro L'
  have i := (roll.leaf 1 (by have : 1 ≤ 2^p := Nat.one_le_pow _ _ (by decide); omega)).invH
  refine (Toll.zero (v:=r.v)).mp ?_
  refine (jump (Toll.zero.mpr (c.across a)) (c:=0) ?_).mono (by simp)
  refine Split.loss _ _ fun y => ⟨fun _ => _,rfl,i (a y)⟩

def fee (B w : ℕ) : ℤ := ↑(B*w : ℕ)+1

theorem booth [Nonempty Y] [Nonempty R]
    (bound : PointerBound.{0})
    (wk : Grid.Works B gap m p u t b)
    (price : ((B * (spanN m p + 1) : ℕ) : ℤ) ≤ lag p)
    (powers : ∀ j ≤ spanN m p + p, ∃ k,
      (wind (R:=R) s H t X).hom ^ (2^j : ℕ) = step s H X k)
    {W : Shell (copies (Y × R) (H.f X))} (base : Kin r.v W.form L) :
    ∃ booth : Dial.Booth r W (wind s H t X) m p (fee B w),
      ∀ k, booth.Clean (step s H X k) := by
  let M := modify r.v L (F 1)
  let L' := modify r.v L (Split.split (F 1))
  have cage : Caged M :=
    (show Caged L from ⟨⟨_,c.spread.low⟩,_,c.spread.high⟩).kin r.weight (kin ..)
  have hit (j) : Toll r.v M M (step s H X j) (fee B w) :=
    (jump (c.hit j) (roll.step j)).mono (by simp [fee])
  let G := fan (F 1) r.weight c.spread
  have eq : cage.flag = G.state := by
    ext i : 1
    rw [Caged.flag_apply]
    rcases le_or_gt i 0 with h | h
    · rw [state_apply]
      change _ = dawn M (-i).toNat
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
    · rw [state_top _ h.le]
      refine top_unique (le_trans (show ⊤ ≤ G.ge 0 by simp)
        (show dawn M (0:ℕ) ≤ _ from dawn_anti M (by simpa using h.le)))
  let box : Dial.Booth r W (wind s H t X) m p (fee B w) := {
    M := M
    L := L'
    kin := base.trans (kin ..)
    cage := cage
    sandwich := (Form.le_iff ..).mpr (Toll.zero.mp ((jump (Toll.id le_rfl)
      (Split.fw (F 1))).mono (by simp)))
    diff := (jump (Toll.id le_rfl) (Split.bw _ roll.shutter)).mono
      (by rw [add_zero]; exact_mod_cast price)
    steady := ⟨c.across_split roll (fun y => t y),
      c.across_split roll (fun y => ((t y)⁻¹ : Λˣ))⟩
    power := fun j h => by
      obtain ⟨k,e⟩ := powers j h
      rw [e]
      exact (hit k).sends r.weight cage cage
    surges := by
      rw [eq]
      rw [show genericRank _ = usualRank from rfl]
      have z := bound (c.pointer roll t wk)
      unfold Surges
      exact z
    pos := by
      let := Fintype.ofFinite R
      change 0 < len A.G (bipro _)
      rw [Length.apply_bipro]
      exact Finset.sum_pos (fun _ _ => roll.pos) Finset.univ_nonempty
  }
  refine ⟨box,fun j => box.both (hit j) ?_⟩
  have h := Split.loss (F 1) (fun y => H.φ X (s.hit y j))
    (fun _ => ⟨fun y => H.φ X (s.hit y j), rfl, roll.step j⟩)
  exact (jump (c.hit j) h).mono (by simp [fee])

end Cabin

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart
