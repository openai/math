module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MapFramed

/-!
# Descent through a tag map
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type}
  {A R B S : Type} [CommRing A] [CommRing R]
  [CommRing B] [CommRing S]

lemma Gauge.map_range_iff {f : A →+* B} (hf : Function.Injective f)
    (x : Gauge n E B) :
    (∃ y, map f y = x) ↔
      (∀ e i j, ∃ a, f a = matrix x e i j) ∧
      (∀ e i j, ∃ a, f a = matrix x⁻¹ e i j) := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [← map_inv]
    exact ⟨fun _ _ _ => ⟨_,rfl⟩,fun _ _ _ => ⟨_,rfl⟩⟩
  · have key (x : Gauge n E B) (h : ∀ e i j, ∃ a, f a = matrix x e i j) :
        ∃ y, MatFamily.map f y = matrix x := by
      choose a ha using h
      exact ⟨fun e => Matrix.of (a e), by ext; apply ha⟩
    intro h
    obtain ⟨u,hu⟩ := key _ h.1
    obtain ⟨v,hv⟩ := key _ h.2
    have huv : u * v = 1 := MatFamily.map_injective hf (by simp [hu,hv])
    have hvu : v * u = 1 := MatFamily.map_injective hf (by simp [hu,hv])
    exact ⟨ofMatrix u v huv hvu,matrix_injective hu⟩

variable [Algebra A R] [Algebra B S]

lemma Coset.descend {f : A →+* B} {g : R →+* S} {hs}
    (h : Function.Injective (algebraMap A R))
    (hg : ∀ x b, algebraMap B S b = g x → ∃ a, algebraMap A R a = x) :
    Function.Injective (map (n := n) (E := E) f g hs) := by
  intro u v
  cases u; cases v; rename_i x y
  rw [map_mk,map_mk,mk_eq_mk,mk_eq_mk]
  rintro ⟨b,hb⟩
  have he : Gauge.map (algebraMap B S) b = Gauge.map g (x⁻¹ * y) := by
    rw [map_mul,map_inv,← hb,inv_mul_cancel_left]
  have key {x : Gauge n E R} {b : Gauge n E B}
      (e : Gauge.map (algebraMap B S) b = Gauge.map g x) (i j k) :
      ∃ a, algebraMap A R a = Gauge.matrix x i j k :=
    hg _ _ (congrArg (fun z => Gauge.matrix z i j k) e)
  obtain ⟨a,ha⟩ := (Gauge.map_range_iff h _).mpr
    ⟨key he,key (b := b⁻¹) (by rw [map_inv,map_inv,he])⟩
  exact ⟨a,mul_eq_of_eq_inv_mul ha⟩

namespace Tags.Hom

variable {P : Profile n E} {D : Tags P A R} {D' : Tags P B S}
  (f : Tags.Hom D D')

lemma descend (h : Function.Injective (algebraMap A R))
    (hg : ∀ x b, algebraMap B S b = f.ambient x → ∃ a, algebraMap A R a = x) :
    Function.Injective (String.map f) := by
  intro u v e
  apply String.ext
  · funext i
    exact Coset.descend (f := f.base) (hs := f.square) h hg (congrArg (fun z => z.lat i) e)
  · funext i
    exact Coset.descend (f := f.base) (hs := f.square) h hg (congrArg (fun z => z.aux i) e)

lemma lift_lang (hf : Function.Injective f.ambient)
    {v : P.VertexData A} {g : Gauge n E R} (x : D'.Framed)
    (hv : Profile.VertexData.map f.base v = x.data)
    (hg : Gauge.map f.ambient g = x.close) :
    g = D.F g * D.trip v := by
  apply Gauge.map_injective hf
  rw [map_mul,f.F,f.map_trip,hv,hg]
  exact x.lang

end Tags.Hom
end OAI.NumberTheory.Langlands.LatticeModifications
