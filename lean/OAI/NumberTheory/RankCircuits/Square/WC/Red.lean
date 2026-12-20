/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {d : W.Bundle R R'}

variable [W.Sound]

theorem mod_sub_dim (a : W.Bundle X X') (U : X.Sub) : t.r.Mod U.dim := by
  rtrop [a.mod_dim, U.dim_nonneg, U.dim_le]

theorem dim_hot (a : W.Bundle X X') (hp : p ∈ t.primes) :
    (X' p).dim = G.res t.bar * X.dim := by
  simpa [a.red_top hp] using a.dim_red hp ⊤

theorem red_bot (a : W.Bundle X X') (hp : p ∈ t.primes) : a.red p ⊥ = ⊥ :=
  Sub.dim_eq_zero.mp (by simp [a.dim_red hp])

theorem mod_dim_hot (a : W.Bundle X X') (hp : p ∈ t.primes) :
    t.r.Mod (X' p).dim := by rw [a.dim_hot hp]; rtrop [a.mod_dim]

theorem red_leak (a : W.Bundle X X') (hp : p ∈ t.primes) (U V : X.Sub) :
    (a.red p U).leak (a.red p V) ≤ G.res t.bar * U.leak V := by
  have h := Sub.dim_mono (le_inf (a.red_mono hp (inf_le_left (a:=U) (b:=V)))
    (a.red_mono hp inf_le_right))
  rw [a.dim_red hp] at h
  rw [Sub.leak, Sub.leak, a.dim_red hp]
  cash

namespace Arrow

omit [W.Sound] in
theorem congr {f g f' g'} (hf : a.Arrow b f f')
    (h : f = g) (h' : ∀ p, f' p = g' p) : a.Arrow b g g' := by
  rwa [← h, ← funext h']

theorem sub {f g f' g'} (hf : a.Arrow b f f') (hg : a.Arrow b g g') :
    a.Arrow b (f-g) (fun p => f' p - g' p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pair {f g f' g'} (hf : a.Arrow b f f') (hg : a.Arrow c g g') :
    a.Arrow (b ×ᵥ c) (f.pair g) (fun p => (f' p).pair (g' p)) := by
  refine (((b.arrow_inl c).comp hf).add ((b.arrow_inr c).comp hg)).congr ?_ ?_
  · ext <;> simp
  · intro; ext <;> simp

theorem prod {f g f' g'} (hf : a.Arrow b f f') (hg : c.Arrow d g g') :
    (a ×ᵥ c).Arrow (b ×ᵥ d) (f.prod g) (fun p => (f' p).prod (g' p)) :=
  (hf.comp (arrow_fst a c)).pair (hg.comp (arrow_snd a c))

theorem copair {f g f' g'} (hf : a.Arrow c f f') (hg : b.Arrow c g g') :
    (a ×ᵥ b).Arrow c (f.copair g) (fun p => (f' p).copair (g' p)) :=
  (hf.comp (arrow_fst a b)).add (hg.comp (arrow_snd a b))

theorem red_maps {f f'} (hf : a.Arrow b f f') (hp : p ∈ t.primes)
    {U : X.Sub} {V : Y.Sub} (h : f.image U ≤ V) :
    (f' p).image (a.red p U) ≤ b.red p V :=
  (hf.red hp U).trans (b.red_mono hp h)

end Arrow

variable (a b)

theorem arrow_swap :
    (a ×ᵥ b).Arrow (b ×ᵥ a) (Hom.swap X Y) (fun _ => Hom.swap _ _) :=
  (a.arrow_snd b).pair (a.arrow_fst b)

theorem arrow_plus :
    (a ×ᵥ a).Arrow a (Hom.plus X) (fun _ => Hom.plus _) :=
  ((a.arrow_fst a).add (a.arrow_snd a)).congr (by ext; simp) (by intro; ext; simp)

theorem red_prod (hp : p ∈ t.primes) (U : X.Sub) (V : Y.Sub) :
    (a ×ᵥ b).red p (U.prod V) = (a.red p U).prod (b.red p V) := by
  apply Sub.eq_of_le_of_dim_ge
  · intro s x hx
    have h₁ : (Hom.fst ..).image (U.prod V) ≤ U := by
      simp [Hom.image_le_iff]; exact fun _ h _ => h
    have h₂ : (Hom.snd ..).image (U.prod V) ≤ V := by simp [Hom.image_le_iff]
    simpa using And.intro
      (Hom.map_mem ((a.arrow_fst b).red_maps hp h₁) hx)
      (Hom.map_mem ((a.arrow_snd b).red_maps hp h₂) hx)
  · simp [dim_red _ hp, Sub.dim_prod, mul_add]
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
