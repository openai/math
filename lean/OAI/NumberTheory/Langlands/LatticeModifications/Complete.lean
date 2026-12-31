module

public import OAI.NumberTheory.Langlands.LatticeModifications.Battery
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.LatticeModifications.Affine
import OAI.NumberTheory.Langlands.AG.CoreAffine

/-! Completeness for the Frobenius equation. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {a : ℕ}
  {X : Space k} {A : CommAlgCat.{0} k}
variable {t u l m : ℕ∞} {B : CommAlgCat.{0} k}

variable {s : ℕ → ℕ∞} (mono : Monotone s) (high : ∀ m : ℕ, (m : ℕ∞) < s m)

namespace jetPerf
omit [Finite E]

private lemma coreBij (t : ℕ∞) :
    Function.Bijective ((jetPerf p k n E t).map (core.proj p A)) :=
  (Space.isIso_iff_bijective _).mp
    (((jet.isAffine ..).perfection p).isIso_coreProj p) _

include mono high in
lemma complete (x : ∀ m, jetPerf p k n E (s m) A)
    (h : ∀ m, (lower (mono m.le_succ)).app (x (m+1)) = x m) :
    ∃ y : jetPerf p k n E ⊤ A, ∀ m, (lower le_top).app y = x m := by
  choose z hz using fun m => (coreBij _).surjective (x m)
  obtain ⟨g,hg⟩ := Gauge.complete_frames s mono high (fun m => raw (z m)) (fun m => by
    rw [← raw_lower]
    exact congrArg raw ((coreBij _).injective (by rw [← Hom.naturality,hz,hz,h])))
  exact ⟨(jetPerf ..).map (core.proj p A) (trunc _ g), fun m => by
    rw [Hom.naturality,lower_trunc, ← hz]
    congr 1
    exact raw.injective (by rw [raw_trunc,hg])⟩


include high in
lemma separated {x y : jetPerf p k n E ⊤ A}
    (h : ∀ m, (lower (le_top (a := s m))).app x = (lower le_top).app y) : x = y := by
  obtain ⟨x,rfl⟩ := (coreBij _).surjective x
  obtain ⟨y,rfl⟩ := (coreBij _).surjective y
  congr 1
  apply raw.injective; funext e; apply Units.ext; ext i j m hm
  have g := h m
  rw [Hom.naturality,Hom.naturality] at g
  have g := congrArg raw ((coreBij _).injective g)
  rw [raw_lower,raw_lower] at g
  rw [← JetRing.coeff_lower le_top _ _ (high m), ← JetRing.coeff_lower le_top
    ((raw y e).val i j) _ (high m)]
  exact congrArg (fun z => ((z e).val i j).coeff m (high m)) g

end jetPerf
namespace isoJet

include high in
lemma separated {x y : isoJet p k n E ⊤ A}
    (xs : (src ..).app x = latSpace.std p n E A)
    (h : ∀ m, (lower (le_top (a := s m))).app x = (lower le_top).app y) : x = y := by
  have eqs := congrArg (src ..).app (h 0)
  have eqt := congrArg (tgt ..).app (h 0)
  rw [src_lower_app,src_lower_app,xs] at eqs
  rw [tgt_lower_app,tgt_lower_app] at eqt
  have pos : (0 : ℕ∞) < ⊤ := by simp
  obtain ⟨a,ha⟩ := exists_pref pos xs xs rfl
  obtain ⟨b,hb⟩ := exists_pref pos eqs.symm xs eqt
  have : a = b := jetPerf.separated high fun m => by
    have hp : 0 < s m := lt_of_le_of_lt bot_le (high m)
    apply (ha.lower le_top hp).unique
    exact (h m).symm ▸ hb.lower le_top hp
  exact ha.eq (this.symm ▸ hb)

include mono high
variable (x : ∀ m, isoJet p k n E (s m) A)
    (h : ∀ m, (lower (mono m.le_succ)).app (x (m+1)) = x m)
    (xs : (src ..).app (x 0) = latSpace.std p n E A)

include h xs

private lemma here (q : isoJet p k n E ⊤ A)
    (e : (lower le_top).app q = x 0) :
    ∃ y : isoJet p k n E ⊤ A, ∀ m, (lower le_top).app y = x m := by
  have p (m) : 0 < s m := lt_of_le_of_lt bot_le (high m)
  let c := (reverse ..).app q
  have r : Receives c q := ⟨by rw [← e,src_lower_app] at xs; exact xs,
    (src_reverse_app _).symm⟩
  have all (m) : Receives ((lower le_top).app c) (x m) := by
    induction m with
    | zero => rw [← e]; exact r.lower _
    | succ m ih =>
      rcases ih with ⟨f,g⟩
      rw [← h m,src_lower_app] at f
      rw [← h m,tgt_lower_app,src_lower_app] at g
      exact ⟨f,by rwa [src_lower_app]⟩
  choose b hb using fun m => (r.lower _).pref (p m) (all m)
  obtain ⟨z,hz⟩ := jetPerf.complete mono high b fun m => by
    have t := (hb (m+1)).lower (mono m.le_succ) (p m)
    rw [h,← Space.comp_app,lower_lower] at t
    exact t.unique (hb m)
  obtain ⟨y,_,g⟩ := r.split (by simp) z
  exact ⟨y, fun m => (g.lower le_top (p m)).eq (by rw [hz]; exact hb m)⟩


lemma complete :
    ∃ y : isoJet p k n E ⊤ A, ∀ m, (lower le_top).app y = x m := by
  have s {B} (φ : A ⟶ B) :
      (src ..).app ((isoJet ..).map φ (x 0)) = latSpace.std p n E B := by
    rw [Hom.naturality,xs,latSpace.map_std]
  have cover : ZLocal A fun φ =>
      ∃ y : (isoJet p k n E ⊤) _, ∀ m, (lower le_top).app y = (isoJet ..).map φ (x m) :=
    (lower_zarSurj le_top (x 0)).mono fun φ ⟨q,e⟩ =>
      here mono high _ (fun m => by rw [Hom.naturality,h]) (s φ) q e
  obtain ⟨y,hy⟩ := Zariski.exists_point _
    (fun {_ _} ψ {_ _} g m => by rw [Hom.naturality,g,Space.map_comp])
    (fun {_ φ _ _} f g => separated high (by
      have t := s φ
      rwa [← f 0,src_lower_app] at t) fun m => (f m).trans (g m).symm)
    cover
  exact ⟨y,fun m => ZariskiSep.eq_of_locEq (cover.mono fun φ ⟨_,g⟩ => by
    rw [← Hom.naturality,hy φ _ g,g])⟩

end isoJet
end OAI.NumberTheory.Langlands.LatticeModifications
