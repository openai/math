module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Voucher
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Range
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps

/-!
# Altitude and local bands

Far geometry: compare from an altitude band to every neighboring band.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands
open Logic.Langlands.Pulse Real

/-- Far altitude band. -/
def summit (S : ℝ) : Band := ⟨S/2,1/10,exp (S/4)⟩

lemma summit_good (S : ℝ) : (summit S).Good :=
  ⟨by norm_num [summit],le_rfl,exp_pos _⟩

lemma summit_other (S : ℝ) : (summit S).other .high = (summit S).m⁻¹ := by
  simp only [summit,Band.other,← exp_neg,← exp_add]
  congr 1; ring

variable [Scope] {T S : ∀ [Tick], ℝ}

/-- Far clock: base exp(T), scales well below summit mass. -/
structure Altitude [Clock] (T S : ∀ [Tick], ℝ) : Prop where
  localBig : Huge (glim T)
  farBig : Huge (glim S)
  room : glim T ≺ₙ glim S
  base_eq : base = (glim T).exp
  budget : PowerGap fuel (glim (summit S).m)

lemma exists_altitude (ht : Huge (glim T)) (hs : Huge (glim S)) (g : glim T ≺ₙ glim S) :
    ∃ _ : Clock, Altitude T S := by
  have h : glim S ≼ₙ glim (S/4) := by
    refine leO_iff.mpr ⟨4,?_⟩; pulse; rw [abs_div]; norm_num; linarith
  have p : 0 < glim (S/4) := by pulse [hs.pos] with p; positivity
  obtain ⟨c,b,k⟩ := start_clock (huge_ex ht) (huge_ex ⟨p,hs.2.trans_le h⟩)
    (powerGap_ex ht p (g.trans_le h))
  exact ⟨c,ht,hs,g,b,k⟩

variable [Clock]
namespace Altitude

open ArithmeticGeometry.Langlands

variable (a : Altitude T S)
include a

lemma placed : Docked S (summit S) where
  good := by pulse; exact summit_good S
  width := (limited_std ((1/10)⁻¹)).moderate
  pose := by
    pulse [a.farBig.one_lt] with d
    simp only [summit,log_exp,abs_le]
    exact ⟨by linarith,by linarith,by constructor <;> linarith⟩

lemma budget' : PowerGap fuel (glim S).exp := by
  refine not_moderate.mp fun m => a.budget.not_moderate (m.of_abs_le ?_)
  pulse [a.farBig.pos] with p
  simp only [summit,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (by linarith)

lemma thin : Negligible fuel (glim (summit S).m⁻¹) :=
  (negligible_inv (ex_pos (glim (S/4))).ne').mpr a.budget.not_moderate

lemma tall : Moderate fuel (glim T).exp :=
  a.base_eq ▸ credit.moderate.trans between.moderate

variable {c : ∀ [Tick], Band}

lemma locally (hc : Neighbor T c) : Docked S c :=
  have w : Window c := ⟨hc.good,
    between.moderate.trans (a.base_eq.symm ▸ hc.width)⟩
  w.placed a.farBig (hc.time.trans_lt a.room) (hc.mass.trans_lt a.room)

lemma tunnel (hc : Neighbor T c) : Tunnel .high (summit S) c := by
  have p : 0 < glim c.m := by pulse [hc.good] with g; exact g.mp
  refine ⟨?_,?_⟩
  · simp only [summit_other,div_eq_mul_inv,glim_mul]
    exact a.thin.mul_moderate (a.tall.trans (moderate_inv_of_log a.localBig p hc.mass))
  · change Negligible _ (glim (exp c.t * c.m / (summit S).m))
    simp only [div_eq_mul_inv,glim_mul]
    exact (a.tall.trans ((moderate_ex a.localBig hc.time).mul
      (moderate_of_log a.localBig p hc.mass))).mul_negligible a.thin

lemma primes (hc : Neighbor T c) :
    Often (∀ p, zone (Band.gap .high (summit S) c) p → p ∈ Pack.band 0 S) := by
  have t := hc.time.trans_lt a.room
  pulse [ltO_iff.mp t 4,(limited_std 16).lt a.farBig] with e s
  intro p zp
  have h : |log p.val - (S/2 - c.t)| ≤ _ := zp
  rw [abs_of_pos (show 0 < S by linarith)] at e
  rw [Pack.mem_band]
  change 0 ≤ log p.val ∧ log p.val ≤ S
  norm_num at e
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,le_abs_self c.t, neg_le_abs c.t]

lemma crest {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
    (r : ∀ [Tick], Recipe L A)
    (hr : Often (r.side = .high ∧ ∀ i, (r.band i).Within (summit S))) :
    Negligible fuel (glim r.crest) := by
  refine a.thin.mono (leO_of_abs_le ?_)
  pulse [hr] with k
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => (r.band i).other r.side)
  rw [Recipe.crest,eq,k.1,← summit_other]
  simp only [Band.other,(k.2 i).eq_mass,abs_mul,abs_of_pos (exp_pos _)]
  gcongr
  exact (k.2 i).left

end Altitude
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
