module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumPicture
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.Transmission.PictureTrans
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumSeed
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumFare
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.DG.FullStable

/-!
Choose BUP and common rigid source. The drop hypothesis gives zoom
inputs, and the horizontal comparison is uniform enough to switch
the base zoom to each of them.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open Lab DG Filter Topology _root_.CategoryTheory

variable {I : Type} {U : UFrame I} {V : Podium} {K : Key}
  {C : DGCat.{0}} {G : Enh C V.C}

public structure Focus (P : Picture V C I) (K : Key) (G : Enh C V.C)
    (δ : I → ℚ) (B : BUP U (fun _ => V.C)) (π : Enh P.R B.cat) : Prop where
  exec : B.Exec (fun _ => DMap.mk G) (DMap.mk (π.comp P.seed))
  seed (X : C.Obj) : ∃ h, B.ob ⟨fun _ => G.ob X, h⟩ = π.ob (P.seed.ob X)
  rep (X : P.R.Obj) : ∃ h, Nonempty (B.ob ⟨P.rep X, h⟩ ≅ π.ob X)
  complete (z : ℂ) : 0 < z.im → (P.price z).Complete
  lens (z : ℂ) : 0 < z.im →
    ∃ p : Price.Zoom B, p.Valid ∧ p.Spec K.γ K.bound ∧
      p.Source (P.price z) π.h ∧
      p.d = K.d ∧ p.Y = z.im ∧ p.δ = (fun i => (δ i : ℝ)) ∧
      p.P = (fun w => V.P.price (pos z w))

section

variable {δ : I → ℚ} {B : BUP U (fun _ => V.C)}

/-- Assemble given common seed data and complete price/lens choices
on some full subcategory. -/
lemma focus_pack (b : B.Valid) (S : B.cat.Obj → Prop) [Stable (B.cat.full S)]
    (hs : ∀ X, ∃ h, S (B.ob ⟨fun _ => G.ob X, h⟩))
    (hp : ∀ z : ℂ, 0 < z.im →
      ∃ H : Price (B.cat.full S).triCat, H.Complete ∧
      ∃ p : Price.Zoom B, p.Valid ∧ p.Spec K.γ K.bound ∧
      p.Source H (B.cat.ι S).h ∧
      p.d = K.d ∧ p.Y = z.im ∧ p.δ = (fun i => (δ i : ℝ)) ∧
      p.P = (fun w => V.P.price (pos z w))) :
    ∃ P π, Focus P K G δ B π := by
  have : Nonempty (Price (B.cat.full S).triCat) := by
    obtain ⟨H,-⟩ := hp Complex.I (by simp)
    exact ⟨H⟩
  choose! H hc hl using hp
  choose bulk gd using hs
  let X := B.q.comp (B.assemble (fun _ => G) bulk)
  have x (i) : S (X.ob i) := gd i
  obtain ⟨seed,e⟩ := Diag.factor_full S X x
  let π := (B.cat.ι S).enh
  have eq : π.comp seed = X := ((B.cat.ι S).enh_comp seed).trans e
  choose rep r using fun y => b.exists_rep (π.ob y)
  let P : Picture V C I :=
    { R := B.cat.full S, seed := seed, price := H, rep := fun y => (rep y).1 }
  refine ⟨P,π,?_,?_,fun y => ⟨(rep y).2,r y⟩,hc,?_⟩
  · change B.Exec _ (DMap.mk (π.comp seed))
    rw [eq]
    exact B.assemble_exec _ _
  · intro i
    exact ⟨bulk i, congrArg (fun Y => Y.ob i) eq.symm⟩
  · intro z hz
    obtain ⟨p,a,c,d,t⟩ := hl z hz
    refine ⟨p,a,c,?_,t⟩
    unfold π
    rw [Strict.enh_h]
    exact d

end

variable {η A vol : ℝ} {f : Hear C}
variable [BUP.Law] [Price.PeakAPI] [U.CI]

public lemma focus (v : V.Valid K η) (s : V.Sharp K A)
    (g : V.Tiny K vol G f) (hv : 0 < vol)
    (δ : I → ℚ) (td : Tendsto (fun i => (δ i : ℝ)) U.f (𝓝[>] 0)) :
    ∃ P, ∃ B : BUP U (fun _ => V.C), ∃ π, Focus P K G δ B π := by
  let z₀ := Complex.I
  have hz₀ : 0 < z₀.im := by simp [z₀]
  let charge z w := V.P.price (pos z w)
  let base i := Price.zoom (charge z₀) K.d (δ i) Complex.I
  let B := BUP.now U (fun _ => V.C) base
  have m : B.MatchesNow base := BUP.matches_now ..
  choose! F drop using s.drop
  let p (z : ℂ) : Price.Zoom B :=
    { priced := m.priced
      P := charge z
      F := F z
      D := K.D, d := K.d, Y := z.im, A := A
      δ := fun i => (δ i : ℝ) }
  have valid : (p z₀).Valid := ⟨drop z₀ hz₀, td, m⟩
  let S := (p z₀).Rigid
  let := valid.spec.stable S (fun _ => Iff.rfl)
  have seed (X) : ∃ h, S (B.ob ⟨fun _ => G.ob X, h⟩) := by
    obtain ⟨b,r⟩ := g.seed_growth v s hv hz₀ X
    exact valid.spec.seed (G.ob X) b r
  suffices ∃ P π, Focus P K G δ B π by
    obtain ⟨P,π,t⟩ := this
    exact ⟨P,B,π,t⟩
  refine focus_pack m.valid S seed ?_
  intro z hz
  obtain ⟨w,e⟩ := valid.spec.switch (q := p z) rfl rfl (drop z hz)
    ⟨_, eventually_mem_nhdsWithin.mono (fun t ht => v.horiz hz₀ hz (w := ⟨0,t⟩) ht)⟩
  obtain ⟨H,j,c⟩ := w.spec.full S (by rw [e]; exact fun _ => Iff.rfl)
  refine ⟨H,c,p z,w,?_,j,rfl,rfl,rfl,rfl⟩
  rw [s.gamma,s.bound]
  exact w.spec

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
