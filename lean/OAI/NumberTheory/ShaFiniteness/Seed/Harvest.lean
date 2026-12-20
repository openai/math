module

public import OAI.NumberTheory.ShaFiniteness.Seed.Cheap
public import OAI.NumberTheory.ShaFiniteness.Seed.Often
public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaFiniteness.Seed.Landing
import OAI.NumberTheory.ShaFiniteness.Seed.Eisenstein
import OAI.NumberTheory.ShaFiniteness.Section.Height

/-!
# Harvest an algebraic point from a section
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

variable {ι : Type*} {E : Geo} {K : Amb} {p q : Nat.Primes}
  {J k : ℕ} {H : ℝ} {A : Pad p → ι → Pt} {f : Pt → ℂ} {Z : Finset Pt} {P : Pt}

private lemma root_auto (hf : OnField E K f) (hr : AllRoots E J f Z)
    (g : AutC) (hg : Fixes g K) (hp : P ∈ Z) : E.auto g P ∈ Z := by
  rw [← hr.zero_iff, hf _ hg, (hr.zero_iff _).mpr hp, map_zero]

private lemma transitive (hf : OnField E K f) (hr : AllRoots E J f Z)
    (hb : Bulk E K J f) (hp : P ∈ Z) :
    ∀ Q ∈ Z, ∃ g : AutC, Fixes g K ∧ E.auto g P = Q := by
  classical
  let Y := Z.filter (fun Q => ∃ g : AutC, Fixes g K ∧ E.auto g P = Q)
  have he : Y = Z := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset ..)
    rw [hr.card]
    apply hb
    · exact ⟨P,Finset.mem_filter.mpr ⟨hp,1,Fixes.one _, by simp⟩⟩
    · exact fun Q hQ => (hr.zero_iff Q).mpr (Finset.mem_filter.mp hQ).1
    · intro g hg Q hQ
      obtain ⟨hz,h,hh,rfl⟩ := Finset.mem_filter.mp hQ
      exact Finset.mem_filter.mpr ⟨root_auto hf hr g hg hz, g*h, hg.mul hh, E.auto_mul ..⟩
  intro Q hQ
  have : Q ∈ Y := he.symm ▸ hQ
  exact (Finset.mem_filter.mp this).2

/-- An algebraic point, split with a fraction k/J hitting each mark. -/
structure Harvest (E : Geo) (K : Amb) (A : Pad p → ι → Pt)
    (k J : ℕ) (H : ℝ) (P : Pt) : Prop where
  alg : P ∈ Algebraic E
  ht : height E P ≤ H
  orbit : ∃ Z : Finset Pt, Z.card = J ∧ ∀ g, Fixes g K → E.auto g P ∈ Z
  defined (e : Pad p) : P ∈ Defined E (K ⊔ padQ e)
  often (L : Amb) [NumberField L] (hKL : K ≤ L) (hp : P ∈ Defined E L) (i) :
    Often L ((k:ℝ) / J) (fun e => dst E e P (A e i) ≤ rad p)

variable [NumberField K]

private lemma harvest_root (hJ : 0 < J)
    (hA : Marks E K A) (hf : Cheap E K J H f)
    (hr : AllRoots E J f Z) (hb : Bulk E K J f)
    (hl : ∀ e, Landed E K A k J e f)
    {H' : ℝ} (hH : H ≤ J * H') :
    ∃ P, Harvest E K A k J H' P := by
  classical
  have : Nonempty Z := Fintype.card_pos_iff.mp (by rwa [Fintype.card_coe,hr.card])
  have hs := (hr.sum_height_le_arch hf.cov (fun _ => hf.fin) hf.arch).trans hH
  obtain ⟨P,hp⟩ : ∃ P : Z, height E P ≤ H' := by
    by_contra! hn
    apply hs.not_gt
    calc
      _ = ∑ _ : Z, H' := by simp [hr.card]
      _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun P _ => hn P)
  refine ⟨P, hr.algebraic (hf.cov.mono (le_alg K)) P, hp,
    ⟨Z,hr.card,fun g hg => root_auto hf.cov hr g hg P.property⟩,
    fun e => (hl e).defined _ (hr.zero P), ?_⟩
  intro L _ hKL hPL i
  choose g hg he using fun Q : Z => transitive hf.cov hr hb P.property Q Q.property
  apply often_cover _ g
  · intro e
    obtain ⟨B,hc,hB⟩ := (hl e).marks i
    let l : B → Z := fun Q => ⟨Q,(hr.zero_iff _).mp (hB _ Q.property).1⟩
    have li : Function.Injective l := fun _ _ h =>
      Subtype.ext (congrArg (fun z : Z => z.val) h)
    refine ⟨Finset.univ.image l, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ li, Finset.card_univ, Fintype.card_coe,
        Fintype.card_coe, hr.card, hc, div_mul_cancel₀ _ (by positivity)]
    intro Q hQ
    have hi : PadIso ((g Q).trans e) e (g Q) := fun _ => rfl
    rw [← hA.dst_auto (hg Q) hi, he]
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hQ
    exact (hB _ Q.property).2
  · intro e g hg h
    have hi : PadIso (g.trans e) e g := fun _ => rfl
    rwa [← hA.dst_auto (hg.mono hKL) hi, hPL g hg]

/-- Spanning plus the numerical conditions produces the desired point. -/
lemma harvest [Pads] [Fintype ι]
    (hp : E.Good p) (hq : E.Good q) (hne : p ≠ q)
    (hA : Marks E K A) (hk : k ≤ p.val)
    {D : ℕ} (hd : ¬ p.val ∣ D) (hg : grid D ≤ Defined E K)
    (hsize : 2*J < D^2) (hJ : Fintype.card ι * k + 2 ≤ J) (he : Even J)
    (hs : TightSpan E K A k J H)
    {H' : ℝ} (hH : log J + (adelicCost K + (3*log p.val + 3*log q.val)) + H ≤ J * H') :
    ∃ P, Harvest E K A k J H' P := by
  have hb : ∀ b ∈ {b | Tight E K A k J H b}, Cheap E K J H b :=
    fun _ h => Tight.toCheap h
  obtain ⟨f,hf,hl,hb'⟩ := prescribe_pair (by omega) hb hs hne
    (force_landing hp hA hk hd hg hsize hJ H) (force_bulk hq he hb)
  have h (e) : Landed E K A k J e f := by
    obtain ⟨d,hd,g,hg,hi⟩ := toRep K e
    exact (hl d hd).transport hA hf.cov hg.inv hi.inv
  obtain ⟨Z,hr⟩ := (h Classical.ofNonempty).all_roots
  obtain ⟨d,hd,-⟩ := exists_rep K (Classical.ofNonempty : Pad q)
  exact harvest_root (by omega) hA hf hr (hb' d hd) h hH

end Seed
end OAI.NumberTheory.ShaFiniteness
