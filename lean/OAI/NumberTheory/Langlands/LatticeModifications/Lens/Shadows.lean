module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits

/-!
# Transporting crossings along literal equality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens

open scoped Ac
open Filter

variable {C : Ac}

open scoped Classical in
def hop (X Y : C) : Mor X Y := if h : X = Y then h ▸ aid X else 0

lemma hop_self (X : C) : hop X X = aid _ := by
  rw [hop, dite_eq_left rfl]

lemma hop_iso {X Y : C} (h : X = Y) : (hop X Y).IsIso := by
  subst Y
  rw [hop_self]
  exact .aid _

private lemma hop_nat {X Y A B : C} {f : Mor X Y} {g : Mor A B} (h : ArrowEq f g) :
    f ≫ₐ hop Y B = hop X A ≫ₐ g := by
  cases h
  rw [hop_self, hop_self, Mor.seq_aid, Mor.aid_seq]

private lemma hop_tensor [Tensor C] {X Y A B : C} (h : X = A) (k : Y = B) :
    hop X A ⊗ₐ hop Y B = hop (X ⊗ₒ Y) (A ⊗ₒ B) := by
  subst A B
  simp [hop_self]

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {X Y : B.N} {X' Y' : ∀ i, (B' i).N} (L : Lens e U e')

/-- A crossing shadows another if over equal wires and with matching identities. -/
structure Shadows (x : L.Cross X X') (y : L.Cross Y Y') : Prop where
  old : X = Y
  later : ∀ᶠ i in U.f, X' i = Y' i
  match_id : L.Pas x y (hop X Y) (fun i => hop (X' i) (Y' i))

lemma shadows_refl (x : L.Cross X X') : L.Shadows x x :=
  ⟨rfl, .of_forall fun _ => rfl, by simpa only [hop_self] using L.pas_aid x⟩

variable {L}

lemma Closed.rewire (h : L.Closed) (x : L.Cross X X')
    (he : X = Y) (he' : ∀ᶠ i in U.f, X' i = Y' i) :
    ∃ y : L.Cross Y Y', L.Shadows x y := by
  obtain ⟨y, hy⟩ := h.along x (hop_iso he).iso (fun i => hop (X' i) (Y' i))
    (he'.mono fun _ => hop_iso)
  exact ⟨y, he, he', hy⟩

variable {V W : B.N} {V' W' : ∀ i, (B' i).N}
  {x : L.Cross X X'} {y : L.Cross Y Y'} {v : L.Cross V V'} {w : L.Cross W W'}

lemma Shadows.tensor (hx : L.Shadows x v) (hy : L.Shadows y w) :
    L.Shadows (L.tensor x y) (L.tensor v w) := by
  refine ⟨by rw [hx.old, hy.old], ?_, ?_⟩
  · filter_upwards [hx.later, hy.later] with i hi hj
    rw [hi, hj]
  · rw [← hop_tensor hx.old hy.old]
    apply (hx.match_id.tensor hy.match_id).congr
    filter_upwards [hx.later, hy.later] with i hi hj
    exact hop_tensor hi hj

private lemma pre_id {y : L.Cross X Y'} {k : ∀ i, Mor (X' i) (Y' i)}
    (hk : L.Pas x y (aid X) k)
    {f : Mor X W} {g : ∀ i, Mor (Y' i) (W' i)}
    (hf : L.Pas x w f (fun i => k i ≫ₐ g i)) : L.Pas y w f g := by
  rw [pas_iff_clasp, Heart.Clasp.rel_iff] at hk hf ⊢
  rw [AF.map_aid, AF.map_aid, Mor.aid_seq] at hk
  rw [hk, hf, Mor.seq_assoc, ← Heart.Clasp.map_seq]
  simp only [AF.map_seq]

lemma Pas.follow {f : Mor X Y} {f' : ∀ i, Mor (X' i) (Y' i)}
    {g : Mor V W} {g' : ∀ i, Mor (V' i) (W' i)}
    (hf : L.Pas x y f f')
    (hx : L.Shadows x v) (hy : L.Shadows y w)
    (e : ArrowEq f g)
    (e' : ∀ᶠ i in U.f, ArrowEq (f' i) (g' i)) : L.Pas v w g g' := by
  cases e
  have k := hx.match_id
  rw [hop_self] at k
  apply pre_id k
  have p := hf.seq hy.match_id
  rw [hop_self, Mor.seq_aid] at p
  exact p.congr (e'.mono fun _ => hop_nat)

lemma pas_zero_src (hz : IsZeroA X)
    (f : Mor X Y) (g : ∀ i, Mor (X' i) (Y' i)) : L.Pas x y f g := by
  rw [pas_iff_clasp, Heart.Clasp.rel_iff]
  have h := L.E.map_isZero (e.eval.map_isZero hz)
  exact (h.eq_from _).trans (h.eq_from _).symm

lemma pas_zero_tgt (hz : IsZeroA Y)
    (f : Mor X Y) (g : ∀ i, Mor (X' i) (Y' i)) : L.Pas x y f g := by
  rw [pas_iff_clasp, Heart.Clasp.rel_iff]
  have h := (L.E.map_isZero (e.eval.map_isZero hz)).of_iso (L.clasp y).iso.symm
  exact (h.eq_to _).trans (h.eq_to _).symm

omit [Serre.Available.{0}] in
private def ziso {X Y : C} (hx : IsZeroA X) (hy : IsZeroA Y) : IsoA X Y :=
  ⟨0, 0, (Mor.zero_seq _ _).trans (Eq.symm hx), (Mor.zero_seq _ _).trans (Eq.symm hy)⟩

lemma Closed.null {K : Ac.{0}} [Tensor K] {G : TFun K B.N}
    {G' : ∀ i, TFun K (B' i).N}
    (h : L.Closed) (s : L.From G G') (he : IsZeroA X)
    (he' : ∀ᶠ i in U.f, IsZeroA (X' i)) :
    Nonempty (L.Cross X X') := by
  obtain ⟨w, _⟩ := h.along (s.cross 0) (ziso (G.map_isZero (.zero _)) he)
    (fun _ => 0) (he'.mono fun i hi => (ziso ((G' i).map_isZero (.zero _)) hi).hom_isIso)
  exact ⟨w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lens
