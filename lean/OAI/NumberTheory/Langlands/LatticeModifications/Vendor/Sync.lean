module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Arch
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Shadows
public import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Folio

/-!
# Synchronizing the grade and bills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor

open scoped Ac
open Filter

open Supply Dust PIT

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {L : Lens e U e'}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Tray}
  {G : TFun K B.N} {G' : ∀ i, TFun K (B' i).N}
  (s : L.From G G')
  (p : Folio E T G) (p' : ∀ i, Folio E T (G' i))

structure Corresponds (ζ : E.Glaze) : Prop where
  dataMatch : Match s p.d (fun i => (p' i).d) ζ
  old : p.Sound
  later : ∀ᶠ i in U.f, (p' i).Sound

structure Sync where
  grade : L.Grade p.r (fun i => (p' i).r)
  bill {A : Tokens} : A ⊆ T.kit.tokens → A.Plain →
    L.Pas (s.cross _) (grade.v _) (p.bill A) (fun i => (p' i).bill A)
  deposit (g) :
    L.Pas (grade.v _) (s.cross _) (p.deposit g) (fun i => (p' i).deposit g)
  withdraw (g) :
    L.Pas (s.cross _) (grade.v _) (p.withdraw g) (fun i => (p' i).withdraw g)

/-- Crossing at one grade with witnesses from the corresponding signed
page. Quantifying over equal cell indices avoids casting architectures;
in multiplying one needn't compare the choices of underlying column
crossings or of page crossings. -/
def Based (g) (v : L.Cross (p.r.v g) (fun i => (p' i).r.v g)) : Prop :=
  ∀ {A}, A ⊆ T.kit.tokens → deg A = g →
    ∀ {c}, T.cell A = c → ∃ a : Arch s p.d (fun i => (p' i).d) c, L.Shadows a.wire v

namespace Corresponds

variable {s p p'} {ζ : E.Glaze} (h : Corresponds s p p' ζ)

include h

lemma based (g : Grade) : ∃ v, Based s p p' g v := by
  have cl : L.Closed := h.dataMatch.closed
  by_cases hg : IsDeg T.kit.tokens g
  · obtain ⟨A, ha, rfl⟩ := hg
    obtain ⟨a⟩ := h.dataMatch.arch (h.old.names.fits ha)
    obtain ⟨v, hv⟩ := cl.rewire a.wire (h.old.obj ha) (h.later.mono fun _ hi => hi.obj ha)
    refine ⟨v, ?_⟩
    rintro B _ he _ rfl
    obtain rfl := deg_injective he
    exact ⟨_, hv⟩
  · obtain ⟨v⟩ := cl.null s (h.old.skip g hg) (h.later.mono fun _ hi => hi.skip g hg)
    exact ⟨v, fun ha he => (hg ⟨_, ha, he⟩).elim⟩

variable {v : ∀ g, L.Cross (p.r.v g) (fun i => (p' i).r.v g)}
  (b : ∀ g, Based s p p' g (v g))

include b

lemma bill {A : Tokens} (ha : A ⊆ T.kit.tokens) (pl : A.Plain) :
    L.Pas (s.cross _) (v _) (p.bill A) (fun i => (p' i).bill A) := by
  have e : T.cell A = ⟨T.base A, ∅⟩ := by rw [Tray.cell, pl.empty_dust]
  obtain ⟨a, hv⟩ := b (deg A) ha rfl e
  exact a.plain.follow (L.shadows_refl (s.cross _)) hv (h.old.plain ha pl)
    (h.later.mono fun _ hi => hi.plain ha pl)

lemma unit :
    L.Pas L.unit (v 0) p.r.unit.hom (fun i => (p' i).r.unit.hom) := by
  have e : T.cell ∅ = ⟨∅, ∅⟩ := by rw [Tray.cell, T.base_empty, T.dust_empty]
  obtain ⟨a, hv⟩ := b 0 (Finset.empty_subset _) deg_empty e
  exact a.unit.follow (L.shadows_refl _) hv h.old.unit (h.later.mono fun _ hi => hi.unit)

lemma cash (g) :
    L.Pas (v g) (s.cross _) (p.deposit g) (fun i => (p' i).deposit g) ∧
      L.Pas (s.cross _) (v g) (p.withdraw g) (fun i => (p' i).withdraw g) := by
  by_cases hg : IsDeg T.kit.tokens g
  · obtain ⟨A, ha, rfl⟩ := hg
    obtain ⟨a, hv⟩ := b (deg A) ha rfl rfl
    have hs : L.Shadows (s.cross ((E.mill T).safeCol (T.cell A)))
        (s.cross (E.collect T (deg A))) := by
      rw [Costumer.collect, Tray.voucher_eq ha]
      exact L.shadows_refl _
    exact ⟨a.stow.follow hv hs (h.old.deposit ha) (h.later.mono fun _ hi => hi.deposit ha),
      a.draw.follow hs hv (h.old.withdraw ha) (h.later.mono fun _ hi => hi.withdraw ha)⟩
  · have z := h.old.skip g hg
    exact ⟨Lens.pas_zero_src z _ _, Lens.pas_zero_tgt z _ _⟩

lemma mul {g k l : Grade} (e : g + k = l) :
    L.Pas (L.tensor (v g) (v k)) (v l) (p.r.mul e) (fun i => (p' i).r.mul e) := by
  by_cases hl : IsDeg T.kit.tokens l
  swap
  · exact Lens.pas_zero_tgt (h.old.skip l hl) _ _
  by_cases hg : IsDeg T.kit.tokens g
  swap
  · exact Lens.pas_zero_src ((tRight (p.r.v k)).map_isZero (h.old.skip g hg)) _ _
  by_cases hk : IsDeg T.kit.tokens k
  swap
  · exact Lens.pas_zero_src ((tLeft (p.r.v g)).map_isZero (h.old.skip k hk)) _ _
  obtain ⟨A, ha, rfl⟩ := hg
  obtain ⟨D, hd, rfl⟩ := hk
  obtain ⟨C, hc, rfl⟩ := hl
  obtain ⟨x, hx⟩ := b _ ha rfl rfl
  obtain ⟨y, hy⟩ := b _ hd rfl rfl
  obtain ⟨z, hz⟩ := b _ hc rfl rfl
  exact (z.mult x y).follow (hx.tensor hy) hz (h.old.mul e hc)
    (h.later.mono fun _ hi => hi.mul e hc)

omit b in
lemma sync : Nonempty (Sync s p p') := by
  choose v b using h.based
  exact ⟨⟨v, h.mul b, h.unit b⟩, h.bill b, fun g => (h.cash b g).1, fun g => (h.cash b g).2⟩

end Corresponds
end OAI.NumberTheory.Langlands.LatticeModifications.Vendor
