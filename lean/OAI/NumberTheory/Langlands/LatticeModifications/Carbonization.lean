module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Carbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Episode
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Pool
import OAI.NumberTheory.Langlands.Length.Sec
import Mathlib.Tactic.Linarith

/-!
# Bare cube criterion

Take a KS session where

* the limiting normalized layer ranks are the pledged gross sizes,
* the endpoint stickers contain the slices at the chosen slab height.

Then if it wins all the bare cube prices meet the desired floor (or,
equivalently, the bare balance is negligible on the upper side). Uses
the chord inequality to pass from thin prices to ambient prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac Topology

namespace Mirror.Gear

open Depths

private lemma chord {C : Ac} [Abel C] [Measured C] [TauDepth C]
    {X : C} (A : Sb X) (h) :
    (len C).sb (A ⊔ D h X) - (len C).sb (D h X) =
      (len C).h X h - (len C).h A.quot h := by
  have t := (len C).sb_pull A.proj (D h A.quot)
  rw [A.proj_epic.range,inf_top_eq,← push_D h A.proj_epic,Mor.pull_push,
    Sb.ker_proj,push_D h A.proj_epic,sup_comm] at t
  rw [t,(len C).sb_D,(len C).sb_D]
  have : (len C).sb A + len C A.quot = len C X := ((len C).add A.short).symm
  linarith only [this]

lemma cost_skim (G : Gear) {X Y : G.N}
    (A : G.c.Cut X) (f : Mor X Y) {B : G.c.Cut Y}
    {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ G.c.W) (hb : D h _ ≤ B) :
    G.c.cost A f B ≤ h * G.c.counter.cost f := by
  apply (G.c.cost_mono f le_top hb).trans
  let V := G.g.ev Y
  let S : Sb V := G.c.map f ⊤
  have kill := (G.g.killed Y).quot S
  have eq : (len G.C).sb S + len G.C S.quot = G.c.W * G.c.rank Y :=
    ((len G.C).add S.short).symm.trans (G.g.len_ev Y)
  rw [Palet.cost_counter,Palet.cost,Palet.cost,G.c.size_bot,sup_bot_eq,sub_zero]
  change (len G.C).sb (S ⊔ _) - (len G.C).sb _ ≤ _
  rw [chord,G.g.h,min_eq_left hu,max_eq_left hl]
  have ineq := (len G.C).h_chord S.quot le_rfl hl hu
  rw [Length.sec,(len G.C).h_killed kill,(len G.C).h_zero] at ineq
  apply (sub_le_sub le_rfl ineq).trans
  change _ ≤ h * ((len G.C).sb S / G.c.W)
  rw [eq_sub_of_add_eq eq]
  rw [sub_zero,sub_zero,sub_zero,sub_div,mul_div_cancel_left₀ _ G.c.pos.ne']
  exact le_of_eq (by ring)

end Mirror.Gear

namespace Pillar.Session

open Filter Cube Mirror Fire
open Custodian (studios)

variable {I : Type} {U : UFrame I} {g : I → Gear}
universe u
variable {Y : Yard.{u}} {n : ℕ} {T : Tile Y n}
variable (c : Cash U) (M : Session (studios g) T)

structure Dry : Prop where
  low : T.lo = 0
  width : 0 < T.W
  mass s : c.pays (fun i => (g i).c.rank (M.X s i)) (Y.gross (T.z s))
  thick : ∀ᶠ i in U.f, T.W ≤ (g i).c.W ∧
    ∀ s, Depths.D T.W ((g i).c.ev _) ≤ M.S s (addC (T.a s) T.W) i

variable {M c}

private lemma total (d : M.Dry c) (r : M.Mixing)
    (run : ∀ᶠ i in U.f, (g i).c.rank (r i).C = 1)
    (k : ℕ) :
    c.pays (fun i => (g i).c.rank (bipro fun s : Layer n k => M.bed r i s))
      (∑ s : Layer n k, Y.gross (T.z s)) := by
  refine (tendsto_finsetSum (Finset.univ (α := Layer n k)) (fun s _ => d.mass s)).congr' ?_
  filter_upwards [run] with i hi
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  symm; congr 1
  exact ((g i).c.rank_bipro (fun s : Layer n k => M.bed r i s)).trans
    (Finset.sum_congr rfl fun s _ =>
      ((g i).c.isRank.tensor ..).trans (by erw [show (g i).c.rank _ = _ from hi,mul_one]))

private lemma skim (d : M.Dry c) (r : M.Mixing) :
    ∀ᶠ i in U.f, ∀ k,
      M.price r k T.a (fun s => addC (T.a s) T.W) i ≤
        T.W * (g i).c.counter.cost (diff _ (M.edge r i) k) := by
  filter_upwards [d.thick] with i hi
  intro k
  apply (g i).cost_skim _ _ d.width.le hi.1
  let X := fun s : Layer n (k+1) => M.X s i
  have e := (g i).g.pool_floor (r i).C X T.W
  exact e.ge.trans ((g i).g.pool_mono (r i).C (fun s => hi.2 s))

private lemma ash_layer (d : M.Dry c) (w : M.Won c) (r : M.Mixing)
    (run : ∀ᶠ i in U.f, (r i).Runs (g i).c.rank (fun j => M.x j i)) (k) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ i in U.f, balance (g i).c.counter _ (M.edge r i) k ≤ ε * c.unit i := by
  have lo := w r run k (by rw [Tile.At,d.low]; exact Nat.zero_le _)
    _ (mul_pos d.width (half_pos he))
  have hi := (total d r (run.mono fun _ h => h.one) k).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))
  filter_upwards [c.pos,skim d r, lo, hi] with i hp hs hl hh
  let D := (g i).c.counter
  let back := incoming D _ (M.edge r i) k
  let front := D.cost (diff _ (M.edge r i) k)
  have floor : (∑ s : Layer n k, Y.gross (T.z s)) ≤
      (back + front) / c.unit i + ε/2 := by
    apply (mul_le_mul_iff_right₀ d.width).mp
    rw [Finset.mul_sum,mul_add, ← mul_div_assoc,mul_add,add_comm (_*back)]
    refine le_trans hl (add_le_add (div_le_div_of_nonneg_right ?_ hp.le) le_rfl)
    rw [Pi.add_apply]
    refine add_le_add (hs k) ?_
    cases k with
    | zero => simp [back,incoming]
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      exact hs k
  have hh' : (g i).c.rank (bipro fun s : Layer n k => M.bed r i s) / c.unit i ≤
      (back+front) / c.unit i + ε :=
    le_trans (le_of_lt hh)
      ((add_le_add floor le_rfl).trans_eq (by rw [add_assoc,add_halves]))
  apply (div_le_iff₀ hp).mp
  erw [balance, sub_sub, sub_div]
  exact sub_le_iff_le_add'.mpr hh'

theorem Won.ash (w : M.Won c) (d : M.Dry c) (r : M.Mixing)
    (run : ∀ᶠ i in U.f, (r i).Runs (g i).c.rank (fun j => M.x j i)) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ k, balance (g i).c.counter _ (M.edge r i) k ≤ ε * c.unit i := by
  have a := (eventually_all_finset (Finset.range (n+1))).mpr fun k _ => ash_layer d w r run k he
  filter_upwards [a,c.pos] with i ha hp
  intro k
  by_cases hk : k < n+1
  · exact ha k (Finset.mem_range.mpr hk)
  have : IsEmpty (Layer n k) := ⟨fun s => by
    have := level_add_codim s.val; rw [s.property] at this; omega⟩
  refine le_trans ?_ (mul_pos he hp).le
  have z := (g i).c.rank_bipro (fun s : Layer n k => M.bed r i s)
  rw [Finset.sum_of_isEmpty] at z
  erw [balance,sub_sub]
  exact sub_nonpos.mpr (z.le.trans (add_nonneg (by
    cases k
    · exact le_rfl
    · exact div_nonneg ((g i).c.cost_nonneg ..) (g i).c.pos.le)
    (div_nonneg ((g i).c.cost_nonneg ..) (g i).c.pos.le)))

end Pillar.Session
end OAI.NumberTheory.Langlands.LatticeModifications
