module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Slots
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race
import OAI.NumberTheory.Langlands.Settlement

/-!
# Speed order
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A : Tokens}

variable {F : Face} {t u : Token} {Y : Badges} {x y : Badge}

lemma stroke_lags
    (a : x ∈ (S.stroke d t).badges) (b : y ∈ (S.stroke d u).badges)
    (e : T.kit.score t < T.kit.score u) : T.lags x y := by
  obtain ⟨_,_,_,_,_,rfl⟩ := Stroke.core a
  obtain ⟨_,_,_,_,_,rfl⟩ := Stroke.core b
  exact Tray.lags_core e

lemma faster (T : Tray) (g : Y ∈ (S.stroke d t).grains)
    (a : x ∈ Y) (b : y ∈ (S.stroke d t).paid) : T.lags x y := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp g
  obtain ⟨_,_,_,_,rfl⟩ := Stroke.grain_core a
  obtain ⟨_,_,_,_,rfl⟩ := Stroke.paid_core b
  refine .inr ⟨rfl,Request.exp_lt.mpr ?_⟩
  simp [Request.priority,Prod.Lex.lt_iff]

lemma Legible.dust_lags (p : S.Legible d T) (a : A ⊆ T.kit.tokens)
    (y : Y ∈ S.dust d A) : (T.shelf F).Lags Y (S.base d A) := by
  obtain ⟨t,m,g⟩ := mem_biUnion.mp y
  intro _ x
  obtain ⟨_,k⟩ := (S.stroke d t).paid_ne
  exact ⟨_,mem_biUnion.mpr ⟨_,m,k⟩,
    (p.slot (a m) (Stroke.grains_sub g x)).trans (p.slot (a m) (Stroke.paid_sub k)).symm,
    faster _ g x k⟩

lemma mark_first (S : Scheme) (d : Draft) {m : Marker} {s : ℕ}
    (h : T.kit.Marked A m) (sm : s ∈ m.slots) :
    (T.shelf F).First s (S.base d A) (m.badge s) := by
  have p : m.badge s ∈ (S.stroke d (m.token s)).paid := by
    rw [paid_dry _ _ (m.plain _ (Marker.token_mem sm))]
    exact mem_singleton_self _
  refine ⟨mem_biUnion.mpr ⟨_,h.subset (Marker.token_mem sm),p⟩, rfl, ?_⟩
  intro x a e n
  obtain ⟨t,u,k⟩ := mem_biUnion.mp a
  by_cases v : t ∈ m.word
  · rw [paid_dry _ _ (m.plain t v),mem_singleton] at k
    exact (h.pay sm).2 x (mem_image.mpr ⟨_,u,k.symm⟩) e n
  exact stroke_lags (Stroke.paid_sub k) (Stroke.paid_sub p)
    (h.before _ (mem_sdiff.mpr ⟨u,v⟩) _ (Marker.token_mem sm))

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
