module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Grid
public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Resonance
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile
import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Pull

/-! Transfer of closed subgroups, by passing window profiles. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

namespace Tower.Lat

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable {L K A : T.Lat}

theorem peek_ker (h : K ≤ A) :
    (peek L K L A).ker = A.cut L K := by
  rw [peek_eq le_rfl h, ker_trim]

theorem peek_range (h : L ≤ A) :
    (peek L K A K).range = L.cut A K := by
  rw [peek_eq h le_rfl, range_trim]

private theorem cut_eq_top (h : L ≤ A) : A.cut L K = ⊤ := by
  apply top_le_iff.mp
  intro z _
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  exact mem_cut.mpr ⟨_, h x.property, rfl⟩

end Tower.Lat

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing.Grid

variable [D.Strict] {X : TowerFam M} {x : Tower N} {R : X.Lats} {R' : x.Lat}
variable (G : S.Grid R R')
variable {a b c d : ℝ} {L K A B : X.Lats} {L' K' A' B' : x.Lat}

variable {U V : ∀ i, (X i).Rigid}

theorem cell_peek (ha : c ≤ a) (hb : d ≤ b) :
    (G.cell a b).map (G.cell c d) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (resonant_zero_iff (.of_forall fun i => (R i).down_anti ha)
    (.of_forall fun i => (R i).down_anti hb) (R'.down_anti ha) (R'.down_anti hb)).mp
    (G.resonant 0 (by simpa) (by simpa))

theorem cell_trim (ha : c ≤ a) (hb : d ≤ b) :
    (G.cell a b).map (G.cell c d)
      (fun i => Lat.trim ((R i).down_anti ha) ((R i).down_anti hb)) =
      Lat.trim (R'.down_anti ha) (R'.down_anti hb) := by
  rw [← Lat.peek_eq, ← G.cell_peek ha hb]
  exact congrArg _ (funext fun i => (Lat.peek_eq ((R i).down_anti ha) ((R i).down_anti hb)).symm)

def profile (U : ∀ i, (X i).Rigid) : Profile R' where
  C a b := (G.cell a b).cut (fun i => (U i).cut _ _)
  right a b d h := by
    rw [← G.cell_trim le_rfl h, ← Link.cut_map]
    exact congrArg _ (funext fun i => (U i).cut_right _)
  left {a c} h b := by
    rw [← G.cell_trim h le_rfl, ← Link.cut_comap]
    exact congrArg _ (funext fun i => ((U i).profile (R i)).left h b)

def pass (U : ∀ i, (X i).Rigid) : x.Rigid := (G.profile U).realize

theorem cell_cut (U : ∀ i, (X i).Rigid) (a b : ℝ) :
    (G.cell a b).cut (fun i => (U i).cut _ _) =
      (G.pass U).cut (R'.down a) (R'.down b) :=
  ((G.profile U).realize_cut ..).symm

theorem pass_mono (h : ∀ᶠ i in s.filter, (U i).sg ≤ (V i).sg) :
    (G.pass U).sg ≤ (G.pass V).sg := by
  apply Rigid.le_of_cuts R'
  intro a b
  rw [← G.cell_cut, ← G.cell_cut]
  exact Link.cut_mono' _ (h.mono fun _ hi => Rigid.cut_mono hi _ _)

theorem cell_cut_down (a b c : ℝ) :
    (G.cell a b).cut (fun i => ((R i).down c).cut _ _) = (R'.down c).cut _ _ := by
  rcases le_total c a with h|h
  · rw [Lat.cut_eq_top (R'.down_anti h), ← (G.cell a b).cut_top]
    exact congrArg _ (funext fun i => Lat.cut_eq_top ((R i).down_anti h))
  · rw [← Lat.peek_range (R'.down_anti h), ← G.cell_peek h le_rfl, ← Link.cut_range]
    exact congrArg _ (funext fun i => (Lat.peek_range ((R i).down_anti h)).symm)

theorem pass_down (c : ℝ) :
    G.pass (fun i => ((R i).down c).rigid) = (R'.down c).rigid := by
  apply Rigid.sg_injective
  apply le_antisymm <;> apply Rigid.le_of_cuts R' <;> intro a b <;> rw [← G.cell_cut]
  · exact (G.cell_cut_down ..).le
  · exact (G.cell_cut_down ..).ge

theorem pass_roll (t : ℝ)
    (h : ∀ i, ∀ z ∈ (U i).sg, (X i).roll t z ∈ (V i).sg)
    (z : x) (hz : z ∈ (G.pass U).sg) :
    x.roll t z ∈ (G.pass V).sg := by
  obtain ⟨a, ha⟩ := (R'.ev_mem_down z).exists
  apply Rigid.mem_of_cuts ⟨_, R'.down_down_le le_rfl (Lat.roll_mem_down.mpr ha)⟩ R'
  apply Eventually.of_forall
  intro d
  obtain ⟨b, rfl⟩ : ∃ b, d = b+t := ⟨_, (sub_add_cancel d t).symm⟩
  erw [← Lat.shiftWin_cls t _ (R'.down_down_le le_rfl) ⟨z, ha⟩,
    ← Lat.peekShift_eq, ← G.resonant t le_rfl le_rfl, ← G.cell_cut]
  apply Swing.sends (U := fun i => (U i).cut _ _)
  · intro i y hy
    obtain ⟨w, hw, rfl⟩ := Rigid.mem_cut.mp hy
    erw [Lat.peekShift_eq t ((R i).down_down_le le_rfl) ((R i).down_down_le le_rfl),
         Lat.shiftWin_cls]
    exact Rigid.cls_mem _ (h i _ hw)
  · rw [G.cell_cut]
    exact Rigid.cls_mem _ hz

def sub (U : X.Subs) : x.Sub where
  __ := G.pass (fun i => (U i).rigid)
  rolls t z hz := G.pass_roll t (U := fun i => (U i).rigid)
    (V := fun i => (U i).rigid) (fun i _ hi => (U i).rolls t hi) z hz

def Join (L : X.Lats) (L' : x.Lat) : Prop :=
  L.Near s R ∧ G.pass (fun i => (L i).rigid) = L'.rigid

theorem domain (L : X.Lats) : (∃ L', G.Join L L') ↔ L.Near s R := by
  refine ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
  let U := G.pass (fun i => (L i).rigid)
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨b, hb⟩ := h.2
  have hi : U.sg ≤ (R'.down a).rigid.sg := by
    rw [← G.pass_down]; exact G.pass_mono ha
  have lo : (R'.down b).rigid.sg ≤ U.sg := by
    rw [← G.pass_down]; exact G.pass_mono hb
  obtain ⟨c, hc⟩ := (R'.down a).upper
  obtain ⟨d, hd⟩ := (R'.down b).lower
  exact ⟨⟨_, U.adm, ⟨d, hd.trans lo⟩, ⟨c, hi.trans hc⟩,
    fun {t} ht z hz => G.pass_roll t (U := fun i => (L i).rigid)
      (V := fun i => (L i).rigid) (fun i _ hi => (L i).rolls ht hi) z hz⟩, h, rfl⟩

theorem mark (a : ℝ) : G.Join (R.down a) (R'.down a) :=
  ⟨R.down_near a, G.pass_down a⟩

variable {G}

theorem Join.le (h : G.Join L L') (k : G.Join K K')
    (p : ∀ᶠ i in s.filter, L i ≤ K i) : L' ≤ K' := by
  change L'.rigid.sg ≤ K'.rigid.sg
  rw [← h.2, ← k.2]
  exact G.pass_mono p

theorem Join.down (h : G.Join L L') (t : ℝ) : G.Join (L.down t) (L'.down t) := by
  refine ⟨(L.down_near t).trans h.1, Rigid.sg_injective (SetLike.ext fun z => ?_)⟩
  obtain ⟨z, rfl⟩ := (x.roll t).surjective z
  change _ ↔ _ ∈ L'.down t
  rw [Lat.roll_mem_down]
  change _ ↔ _ ∈ L'.rigid.sg
  rw [← h.2]
  constructor
  · intro hz
    have u := G.pass_roll (-t) (V := fun i => (L i).rigid) ?_ _ hz
    · simpa [Tower.roll_roll] using u
    · intro i w hw
      obtain ⟨w, hm, rfl⟩ := (Lat.mem_down (L := L i) (s := t)).mp hw
      rw [Tower.roll_roll, add_neg_cancel, Tower.roll_zero]
      exact hm
  · apply G.pass_roll
    exact fun i _ hi => Lat.roll_mem_down.mpr hi

end StagePortal.Swing.Grid
end OAI.NumberTheory.ShaFiniteness
