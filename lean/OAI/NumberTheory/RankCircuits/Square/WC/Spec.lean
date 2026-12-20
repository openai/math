/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Red
public import OAI.NumberTheory.RankCircuits.Square.WC.GraphOver

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {d : W.Bundle R R'}

/-- Specialisation of a map: prime in domain; reduced graph is the graph. -/
structure Spec (a : W.Bundle X X') (b : W.Bundle Y Y') (p : HPrime)
    (f : X ⟶ₕ Y) (f' : X' p ⟶ₕ Y' p) : Prop where
  mem : p ∈ t.primes
  graph : (a ×ᵥ b).red p f.graph = f'.graph

theorem Spec.unique {f f' g'} (hf : a.Spec b p f f') (hg : a.Spec b p f g') : f' = g' :=
  Hom.graph_injective (hf.graph.symm.trans hg.graph)

theorem Spec.congr {f g f' g'} (hf : a.Spec b p f f')
    (h : f = g) (h' : f' = g') : a.Spec b p g g' := by rwa [← h,← h']

variable [W.Sound]

namespace Spec

theorem of_le {f f'} (hp : p ∈ t.primes)
    (h : (a ×ᵥ b).red p f.graph ≤ f'.graph) : a.Spec b p f f' :=
  ⟨hp, Sub.eq_of_le_of_dim_ge h (by rw [dim_red _ hp, Hom.dim_graph, Hom.dim_graph, a.dim_hot hp])⟩

theorem of_ge {f f'} (hp : p ∈ t.primes)
    (h : f'.graph ≤ (a ×ᵥ b).red p f.graph) : a.Spec b p f f' :=
  ⟨hp, (Sub.eq_of_le_of_dim_ge h (by rw [dim_red _ hp, Hom.dim_graph, Hom.dim_graph,
    a.dim_hot hp])).symm⟩

/-- Equations tested using structural arrows. -/
theorem pull {f f'} (hf : b.Spec c p f f') {g g' h h'}
    (hg : a.Arrow b g g') (hh : a.Arrow c h h')
    {U : X.Sub} (e : ∀ x : X.El ⊤, x ∈ₕ U → f (g x) = h x)
    {s : Obs G} (x : (X' p).El s) (hx : x ∈ₕ a.red p U) :
    f' (g' p x) = h' p x := by
  have e₀ : (g.pair h).image U ≤ f.graph := Hom.image_le_iff.mpr (by simpa)
  simpa [hf.graph] using Hom.map_mem ((hg.pair hh).red_maps hf.mem e₀) hx

theorem pair {f f' g g'} (hf : a.Spec b p f f') (hg : a.Spec c p g g') :
    a.Spec (b ×ᵥ c) p (f.pair g) (f'.pair g') := by
  apply of_le hf.mem
  intro s x hx
  simp [El.ext_iff]
  constructor
  · simpa using hf.pull (a.arrow_fst (b ×ᵥ c))
      ((b.arrow_fst c).comp (a.arrow_snd (b ×ᵥ c))) (by simp +contextual [El.ext_iff]) x hx
  · simpa using hg.pull (a.arrow_fst (b ×ᵥ c))
      ((b.arrow_snd c).comp (a.arrow_snd (b ×ᵥ c))) (by simp +contextual [El.ext_iff]) x hx

@[elab_without_expected_type]
theorem comp_arrow {f f' g g'} (hg : b.Spec c p g g') (hf : a.Arrow b f f') :
    a.Spec c p (g.comp f) (g'.comp (f' p)) := by
  apply of_le hg.mem
  intro s x hx
  simpa using hg.pull (hf.comp (a.arrow_fst c)) (a.arrow_snd c) (by simp) x hx

theorem prod {f f' g g'} (hf : a.Spec b p f f') (hg : c.Spec d p g g') :
    (a ×ᵥ c).Spec (b ×ᵥ d) p (f.prod g) (f'.prod g') :=
  (hf.comp_arrow (a.arrow_fst c)).pair (hg.comp_arrow (a.arrow_snd c))

theorem graphOver {f f'} (hf : a.Spec b p f f') (U : X.Sub) :
    (a ×ᵥ b).red p (f.graphOver U) = f'.graphOver (a.red p U) := by
  apply Sub.eq_of_le_of_dim_ge
  · unfold Hom.graphOver
    rw [← hf.graph, ← b.red_top hf.mem, ← red_prod _ _ hf.mem]
    exact le_inf (red_mono _ hf.mem inf_le_left) (red_mono _ hf.mem inf_le_right)
  · simp [dim_red _ hf.mem]

theorem red_image {f f'} (hf : a.Spec b p f f') (U : X.Sub) :
    f'.image (a.red p U) ≤ b.red p (f.image U) := by
  simpa [hf.graphOver U] using (a.arrow_snd b).red hf.mem (f.graphOver U)

theorem red_maps {f f'} (hf : a.Spec b p f f')
    {U : X.Sub} {V : Y.Sub} (h : f.image U ≤ V) :
    f'.image (a.red p U) ≤ b.red p V :=
  (hf.red_image U).trans (b.red_mono hf.mem h)

end Spec

@[elab_without_expected_type]
theorem Arrow.spec {f f'} (hf : a.Arrow b f f') (hp : p ∈ t.primes) :
    a.Spec b p f (f' p) := by
  apply Spec.of_ge hp
  have := (a.arrow_id.pair hf).red hp ⊤
  rwa [a.red_top hp, ← Hom.graphOver_eq_image, ← Hom.graphOver_eq_image,
    Hom.graphOver_top, Hom.graphOver_top] at this

theorem spec_id (a : W.Bundle X X') (hp : p ∈ t.primes) :
    a.Spec a p (Hom.id X) (Hom.id _) := a.arrow_id.spec hp

theorem Spec.comp {f f' g g'} (hg : b.Spec c p g g') (hf : a.Spec b p f f') :
    a.Spec c p (g.comp f) (g'.comp f') := by
  apply Spec.of_ge hf.mem
  rw [Hom.graph_comp_eq_image, Hom.graph_comp_eq_image, ← hf.graph]
  exact ((a.spec_id hf.mem).prod hg).red_image f.graph

section

variable (a b)

theorem spec_zero (hp : p ∈ t.primes) :
    a.Spec b p 0 0 :=
  (a.arrow_zero b).spec hp

theorem spec_fst (hp : p ∈ t.primes) :
    (a ×ᵥ b).Spec a p (Hom.fst ..) (Hom.fst ..) :=
  (a.arrow_fst b).spec hp

theorem spec_snd (hp : p ∈ t.primes) :
    (a ×ᵥ b).Spec b p (Hom.snd ..) (Hom.snd ..) :=
  (a.arrow_snd b).spec hp

theorem spec_inl (hp : p ∈ t.primes) :
    a.Spec (a ×ᵥ b) p (Hom.inl ..) (Hom.inl ..) :=
  (a.arrow_inl b).spec hp

theorem spec_inr (hp : p ∈ t.primes) :
    b.Spec (a ×ᵥ b) p (Hom.inr ..) (Hom.inr ..) :=
  (a.arrow_inr b).spec hp

theorem spec_swap (hp : p ∈ t.primes) :
    (a ×ᵥ b).Spec (b ×ᵥ a) p (Hom.swap ..) (Hom.swap ..) :=
  (a.arrow_swap b).spec hp

end

namespace Spec

theorem add {f f' g g'} (hf : a.Spec b p f f') (hg : a.Spec b p g g') :
    a.Spec b p (f+g) (f'+g') :=
  (b.arrow_plus.spec hf.mem).comp (hf.pair hg)

theorem neg {f f'} (hf : a.Spec b p f f') : a.Spec b p (-f) (-f') := by
  exact ((b.arrow_id.neg.spec hf.mem).comp hf).congr (by ext; simp) (by ext; simp)

theorem sub {f f' g g'} (hf : a.Spec b p f f') (hg : a.Spec b p g g') :
    a.Spec b p (f-g) (f'-g') := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem copair {f f' g g'} (hf : a.Spec c p f f') (hg : b.Spec c p g g') :
    (a ×ᵥ b).Spec c p (f.copair g) (f'.copair g') :=
  (hf.comp (a.spec_fst b hf.mem)).add (hg.comp (a.spec_snd b hf.mem))

theorem via_epi {g g' f f'} (hg : a.Spec b p g g')
    (hs : g'.Surjective)
    (h : a.Spec c p (f.comp g) (f'.comp g')) :
    b.Spec c p f f' := by
  apply of_ge h.mem
  intro s x hx
  obtain ⟨y,hy⟩ := hs x.fst
  have hh := (hg.pair h).red_maps
    (U:=⊤) (V:=f.graph) (by rw [Hom.image_le_iff]; simp)
  rw [a.red_top h.mem] at hh
  simpa [hy, Hom.mem_graph.mp hx] using Hom.map_mem hh (x:=y) Sub.mem_top

theorem via_mono {g g' f f'} (hg : b.Spec c p g g')
    (hi : g'.Injective)
    (h : a.Spec c p (g.comp f) (g'.comp f')) :
    a.Spec b p f f' := by
  apply of_le h.mem
  intro s x hx
  have hh := Hom.map_mem (((a.spec_id h.mem).prod hg).red_image f.graph) hx
  rw [← Hom.graph_comp_eq_image,h.graph] at hh
  exact Hom.mem_graph.mpr (hi (by simpa using hh))

theorem inv {f f'} (hf : a.Spec b p f f') (h : f.Bijective) (h' : f'.Bijective) :
    b.Spec a p (f.inv h) (f'.inv h') := by
  apply hf.via_epi h'.2
  exact (a.spec_id hf.mem).congr (by ext; simp) (by ext; simp)

theorem red_eq {f f'} (hf : a.Spec b p f f') (hi : f'.Injective) (U : X.Sub) :
    b.red p (f.image U) = f'.image (a.red p U) := by
  symm
  refine Sub.eq_of_le_of_dim_ge (hf.red_image U) ?_
  rw [b.dim_red hf.mem, hi.dim_image, a.dim_red hf.mem]
  exact mul_le_mul_of_nonneg_left (f.dim_image_le U) (by rtrop)

end Spec

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
