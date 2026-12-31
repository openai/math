module

public import OAI.NumberTheory.Langlands.Reel.Studio
public import OAI.NumberTheory.Langlands.Reel.Stage.Projection
public import OAI.NumberTheory.Langlands.BlochKato.Movie.Produced

/-!
# Producing sound movies
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel
open _root_.Filter
variable [PeriodRings]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {ℓ : ℕ} [Fact ℓ.Prime] {D : Hub} {ι : QpBar ℓ ≃+* ℂ} {j : Port D ι}
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

variable {n m : ℕ}
open BlochKato

abbrev Stage.onMask (e : ClosureHom ℚ F)
    (b : Stage (integers D.K) (AbsGal F) n m) :=
  b.comp (maskHom e)

lemma Stage.Meets.models {b : Stage (integers D.K) (AbsGal F) n m}
    {X : FRep (QpBar ℓ) (AbsGal F)} (h : b.Meets j X) (e : ClosureHom ℚ F) :
    Models j (fieldMask.view e X) (b.onMask e).V := by
  obtain ⟨x,t⟩ := h.model
  exact ⟨x,fun g => DFunLike.congr_fun t.symm (maskHom e g)⟩

variable {P : Param (galMask K (fieldMask e))} {O : Origins K} {w : ℤ}

def Screens (P : Param (galMask K (fieldMask e))) (O : Origins K)
    (w : ℤ) (b : Stage (integers D.K) (fieldMask e) n m) (l : ℕ) (M : GField) : Prop :=
  ∃ (C : Reel K) (f : C.Film D), ∃ τ Y d enc,
    let B : Movie K n m := ⟨C,D,f,τ,Y,d,enc⟩
    B.Sound ∧ B.Produced O ∧ b.Shows τ Y ∧ b.Tracks C l ∧
      Printed τ w P b.V ∧ C.mask = M ∧ C.hue = GField.qi

variable [GeoAPI] [StabProjection K] [PrimeDistribution K]


private lemma batch_two (stk : Stock K)
    {b : Stage (integers D.K) (fieldMask e) n m}
    (a : Cutout b.V) (z : Cutout b.R) (gx : Captured j a.big) (gy : Captured j z.big)
    (O : Origins K) {s : Set Nat.Primes} (hs : s ∈ cofinite)
    (M : GField) (mm : M.U = fieldMask e) (l : ℕ) (q : LieQuotient K) :
    ∃ (C : Reel K) (f : C.Film D), Batch f O M GField.qi M s ∧ q ≤ C.base ∧
      a.Caught C l ∧ z.Caught C l := by
  let inks : Bool → Ink D (fieldMask e)
    | false => a.filmInk
    | true => z.filmInk
  have c : ∀ i, Continuous (inks i).mat := by
    rintro (_|_)
    · exact gx.cont.comp continuous_subtype_val
    · exact gy.cont.comp continuous_subtype_val
  have quiet : ∀ i, ∀ᶠ p in cofinite, (inks i).Quiet K p := by
    rintro (_|_)
    · exact a.quiet gx
    · exact z.quiet gy
  obtain ⟨C,f,b,q,h⟩ := stk.batch inks c quiet O M _ M mm hue_qi hs l q
  exact ⟨C,f,b,q,h false,h true⟩

theorem Matched.screens (stk : Stock K) (st : Studio) (water : Water ι)
    {X : FRep (QpBar ℓ) (AbsGal F)}
    (h : Matched ι w (fieldMask.view e X) P) (dim : X.dim = n) (pos : 0 < m)
    (O : Origins K) (M : GField) (mm : M.U = fieldMask e) :
    ∀ᶠ u in water.flow, ∀ b : Stage (integers u.1.K) (AbsGal F) n m,
      b.Meets u.2 X → ∀ l, Screens P O w (b.onMask e) l M := by
  obtain ⟨E,fd,d,s,q,hs,t⟩ := h.develop dim
  filter_upwards [water.field E] with u hu b g l
  let β := b.onMask e
  have v : β.Valid := g.valid.comp _
  obtain ⟨a,gx⟩ : ∃ a : Cutout β.V, Captured u.2 a.big := g.inkV.cutout st e
  obtain ⟨z,gy⟩ : ∃ z : Cutout β.R, Captured u.2 z.big := g.inkR.cutout st e
  obtain ⟨C,f,r,q',x,y⟩ := batch_two stk a z gx gy O hs M mm l q
  have read : C.Reads (fieldMask e) := by rw [Reads,r.mask,mm]
  obtain ⟨τ,p,vτ⟩ := t u.2 hu (g.models e) C read r.realizes
    (fun k => x.read k (Nat.le_add_left ..)) r.good q'
  have vs : Glows β.V τ.V := ⟨p.red,fun k _ => (vτ d le_rfl).V_zero k⟩
  obtain ⟨Y,sh,s⟩ := Stage.hidden v read x y gx gy vs r.standard
  obtain ⟨d',s,dd⟩ := (s.and (eventually_ge_atTop d)).exists
  choose enc palette cert using s
  exact ⟨C,f,τ,Y,d',enc,⟨pos,r.quality,r.film,vτ d' dd,sh.valid v,palette⟩,
    ⟨r.realizes,cert⟩,sh,Stage.tracks x y,p,r.mask,r.hue⟩

end OAI.NumberTheory.Langlands.Reel
