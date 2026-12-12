module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Translate
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Smoothness for homomorphisms

For smooth algebraic groups, test smoothness (resp. étaleness)
of a homomorphism on the Lie maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Hom

variable {R : Type} [CommRing R] [IsLocalRing R]

section

variable {S : Scheme.{0}} {G H : AGp S} {s : S.pt R} (f : G ⟶ H)
  [Smooth G.alg.π] [Smooth H.alg.π]

lemma smoothAt_iff (x : G.pt s) :
    f.alg.hom.SmoothAt x.val.support ↔ Function.Surjective (f.d s) := by
  rw [Scheme.Hom.smoothAt_iff_surjective_relD f.alg.over (alg_val f x)
    (G.alg.π.smoothAt _) (H.alg.π.smoothAt _)]
  have e : (f.tan (x := x) rfl) ∘ translate x = translate (f.pt _ x) ∘ f.d s :=
    funext (tan_translate f rfl)
  change Function.Surjective (f.tan (x := x) rfl) ↔ _
  rw [← (translate x).surjective.of_comp_iff, e]
  exact Function.Surjective.of_comp_iff' (translate _).bijective _

lemma smoothAt_iff_zero (x : G.alg.X) :
    f.alg.hom.SmoothAt x ↔ f.alg.hom.SmoothAt (G.zeroHom.hom (G.alg.π x)) := by
  let s := G.alg.π.pt (G.alg.X.ptOs x)
  let y : G.pt s := G.mkPt _ rfl
  have hy : y.val.support = x := Scheme.pt.support_ptOs _
  have h0 : (0 : G.pt s).val.support = G.zeroHom.hom (G.alg.π x) := by
    rw [← zeroHom_val, Scheme.pt.support_pt]; simp [s]
  rw [← h0]
  nth_rw 1 [← hy]
  rw [smoothAt_iff, smoothAt_iff]

lemma etaleAt_iff (x : G.pt s) :
    f.alg.hom.EtaleAt x.val.support ↔ Function.Bijective (f.d s) := by
  rw [Scheme.Hom.etaleAt_iff_bijective_relD f.alg.over (alg_val f x)
    (G.alg.π.smoothAt _) (H.alg.π.smoothAt _)]
  have e : (f.tan (x := x) rfl) ∘ translate x = translate (f.pt _ x) ∘ f.d s :=
    funext (tan_translate f rfl)
  change Function.Bijective (f.tan (x := x) rfl) ↔ _
  rw [← (translate x).bijective.of_comp_iff, e]
  exact Function.Bijective.of_comp_iff' (translate _).bijective _

lemma etaleAt_iff_zero (x : G.alg.X) :
    f.alg.hom.EtaleAt x ↔ f.alg.hom.EtaleAt (G.zeroHom.hom (G.alg.π x)) := by
  let s := G.alg.π.pt (G.alg.X.ptOs x)
  let y : G.pt s := G.mkPt _ rfl
  have hy : y.val.support = x := Scheme.pt.support_ptOs _
  have h0 : (0 : G.pt s).val.support = G.zeroHom.hom (G.alg.π x) := by
    rw [← zeroHom_val, Scheme.pt.support_pt]; simp [s]
  rw [← h0]
  nth_rw 1 [← hy]
  rw [etaleAt_iff, etaleAt_iff]

end

variable {k : Type} [Field k] {G H : AGp (Sp k)} (f : G ⟶ H)
  [Smooth G.alg.π] [Smooth H.alg.π]

lemma smooth_iff (s : (Sp k).pt R) :
    Smooth f.alg.hom ↔ Function.Surjective (f.d s) := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt, ← smoothAt_iff f (0 : G.pt s)]
  refine ⟨fun h => h _, fun h x => ?_⟩
  rw [smoothAt_iff_zero, Subsingleton.elim (G.alg.π x) s.support,
    ← Scheme.pt.support_pt, zeroHom_val]
  exact h

lemma etale_iff (s : (Sp k).pt R) :
    Etale f.alg.hom ↔ Function.Bijective (f.d s) := by
  rw [Scheme.Hom.etale_iff_forall_etaleAt, ← etaleAt_iff f (0 : G.pt s)]
  refine ⟨fun h => h _, fun h x => ?_⟩
  rw [etaleAt_iff_zero, Subsingleton.elim (G.alg.π x) s.support,
    ← Scheme.pt.support_pt, zeroHom_val]
  exact h

end OAI.NumberTheory.Transcendence.AGp.Hom
