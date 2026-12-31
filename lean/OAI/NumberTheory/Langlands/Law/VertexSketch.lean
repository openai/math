module

public import OAI.NumberTheory.Langlands.Law.EndVertex
public import OAI.NumberTheory.Langlands.Law.Check
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.BiproDefs

/-! # Extending the endomorphism probe over minor vertices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {B C D E : Ac.{0}} {X : C} [Abel E] [Tensor E] [Measured E]

theorem RespectsSplit.pair_minor {r : ∀ {x y : D}, Mor x y → ℝ} (hr : RespectsSplit r)
    (H : BiAF C B D) {ι : Type} [Fintype ι] {Y Z : C}
    (f : ι → Mor Y Z) (b : Fmt B ι)
    {p : Mor X Y} {i : Mor Y X} (hi : i ≫ₐ p = aid Y)
    {q : Mor X Z} {j : Mor Z X} (hj : j ≫ₐ q = aid Z)
    (g : ι → Mor X X) (h : ∀ l, g l = p ≫ₐ f l ≫ₐ j) :
    r (Fmt.pair H ⟨X,X,g⟩ b) = r (Fmt.pair H ⟨Y,Z,f⟩ b) := by
  have hi' : H.map i (aid b.src) ≫ₐ H.map p (aid b.src) = aid _ := by
    rw [← H.map_seq, hi]; simp
  have hj' : H.map j (aid b.tgt) ≫ₐ H.map q (aid b.tgt) = aid _ := by
    rw [← H.map_seq, hj]; simp
  rw [← hr.post hj' (Fmt.pair H ⟨_,_,f⟩ b), ← hr.pre hi' (_ ≫ₐ _)]
  simp [Fmt.pair, Mor.sum_seq, Mor.seq_sum, ← H.map_seq, h]

namespace PortTarget

open CategoryTheory.Langlands

def sample (P : PortTarget C B D) : Sample C B :=
  ⟨P.cost, fun t => P.r (t.pair P.H)⟩

omit [Abel E] [Measured E] in
abbrev see (j : AF B E) := (tensorBi E).pre (AF.id E) j

theorem seesUnit (P : PortTarget C B D) (j : AF B E) (d : IsoA (j P.u) (tUnit E)) :
    P.SeesUnit (see j) := by
  intro S T f
  change (len E).rk (f ⊗ₐ j.map (aid P.u)) = _
  rw [j.map_aid]
  calc
    _ = (len E).rk (f ▷ₐ tUnit E) := by
      exact (len E).respectsSplit.sq ((tensorBi E).iso (.refl S) d)
        ((tensorBi E).iso (.refl T) d) (by
          change _ ≫ₐ (aid T ⊗ₐ d.hom) = (aid S ⊗ₐ d.hom) ≫ₐ _
          simp [← tMap_seq])
    _ = _ := (len E).respectsSplit.sq _ _ (tRUnit_nat _)

omit [Measured E] [Tensor E] in
private theorem splits {S : E} (e : Mor S S) :
    ∃ (Y : E) (i : Mor Y S) (p : Mor S Y), p ≫ₐ i = e ∧ (e ≫ₐ e = e → i ≫ₐ p = aid _) := by
  refine ⟨_, _, _, e.factor_incl, fun h => ?_⟩
  apply e.range.incl_monic.cancel.mp
  apply e.factor_epic.cancel.mp
  simp; rw [← Mor.seq_assoc, e.factor_incl, h]

theorem toSketch {P : PortTarget C B D} {j : AF B E} (d : IsoA (j P.u) (tUnit E))
    {S T : E} {v₀ : Mor X X → Mor S T} (h₀ : P.Matches (see j) v₀)
    (hs : len E S = P.cost X) (ht : len E T = P.cost X)
    (dom : Set C.Obj)
    (hdom : ∀ Y ∈ dom, ∃ (i : Mor Y X) (p : Mor X Y), i ≫ₐ p = aid Y) :
    ∃ R : Sketch P.sample j, R.dom = dom := by
  classical
  have hu : P.SeesUnit (see j) := P.seesUnit j d
  obtain ⟨v,h,ha⟩ := h₀.normalize hu hs ht
  have ret (Y) : ∃ (i : Mor Y X) (p : Mor X Y), Y ∈ dom → i ≫ₐ p = aid Y := by
    by_cases hY : Y ∈ dom
    · simpa [hY] using hdom Y hY
    · exact ⟨0,0, fun h => (hY h).elim⟩
  choose i p hp using ret
  choose A u q split idem using fun Y => splits (v (p Y ≫ₐ i Y))
  have can (Y) (hY : Y ∈ dom) {Z} (f : Mor Y Z) :
      i Y ≫ₐ p Y ≫ₐ f = f := by rw [← Mor.seq_assoc, hp _ hY, Mor.aid_seq]
  have hq (Y) (hY : Y ∈ dom) : u Y ≫ₐ q Y = aid _ := by
    apply idem; rw [← h.seq hu ha, Mor.seq_assoc, can _ hY]
  let m {Y Z} (f : Mor Y Z) := u Y ≫ₐ v (p Y ≫ₐ f ≫ₐ i Z) ≫ₐ q Z
  have aid_eq (Y) (hY : Y ∈ dom) : m (aid Y) = aid _ := by
    simp [m, ← split, hq Y hY]
  have ext_m {Y Z} (hY : Y ∈ dom) (hZ : Z ∈ dom) (f : Mor Y Z) :
      v (p Y ≫ₐ f ≫ₐ i Z) = q Y ≫ₐ m f ≫ₐ u Z := by
    dsimp only [m]
    rw [Mor.seq_assoc, Mor.seq_assoc, split, ← Mor.seq_assoc (q Y), split, ← h.seq hu ha,
      ← h.seq hu ha]
    simp [can _ hY, can _ hZ]
  have rk_eq {n Y Z} (hY : Y ∈ dom) (hZ : Z ∈ dom) (f : Fin n → Mor Y Z) (b : Fmt B (Fin n)) :
      (len E).rk (Fmt.pair (see j) ⟨_,_,fun l => m (f l)⟩ b) =
      P.r (Fmt.pair P.H ⟨_,_,f⟩ b) := by
    rw [← P.hr.pair_minor P.H f b (hp Y hY) (hp Z hZ) (fun l => p Y ≫ₐ f l ≫ₐ i Z)
      (fun _ => rfl), ← h]
    exact ((len E).respectsSplit.pair_minor (see j) _ b (hq Y hY) (hq Z hZ) _
      (fun l => ext_m hY hZ (f l))).symm
  refine ⟨⟨dom, A, m, aid_eq _, ?_, ?_, ?_, fun t hY hZ => rk_eq hY hZ _ _⟩, rfl⟩
  · intro Y Z _ _ f g
    simp [m, Mor.seq_add, Mor.add_seq, h.add hu]
  · intro Y Z W hY hZ hW f g
    have e (Z) {W} (a : Mor S W) :
        q Z ≫ₐ u Z ≫ₐ a = v (p Z ≫ₐ i Z) ≫ₐ a := by rw [← Mor.seq_assoc, split]
    have e' (a b : Mor X X) {W} (c : Mor S W) :
        v a ≫ₐ v b ≫ₐ c = v (a ≫ₐ b) ≫ₐ c := by rw [← Mor.seq_assoc, ← h.seq hu ha]
    simp [m, e, e', can Z hZ]
  · intro Y hY
    have e : (len E).rk (Fmt.pair (see j) (.one (m (aid Y))) (.one (aid P.u))) =
        P.r (Fmt.pair P.H (.one (aid Y)) (.one (aid P.u))) :=
      rk_eq hY hY (fun _ => aid Y) (.one (aid P.u))
    unfold Fmt.one at e
    simp [Fmt.pair, aid_eq Y hY, hu.len_eq] at e
    exact e

end PortTarget
end OAI.NumberTheory.Langlands.Law

