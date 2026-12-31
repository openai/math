module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Actor

/-!
# Framed lift given panel frames and a closing frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags.Hom

variable {n : ℕ} {E : Type}
  {A R B S : Type} [CommRing A] [CommRing R]
  [CommRing B] [CommRing S]
  [Algebra A R] [Algebra B S] {P : Profile n E}
  {D : Tags P A R} {D' : Tags P B S}

lemma present (f : Tags.Hom D D')
    (hinj : ∀ {m : ℕ} {F : Type}, Function.Injective (coset (m := m) (F := F) f))
    (x : D'.String)
    (c : Gauge n E R)
    (hc : Coset.mk B (Gauge.map f.ambient c) = x.lat (Fin.last _))
    (t : (i : P.Panel) → Gauge (P.size i) (P.Factors i) R)
    (ht : ∀ i,
      Coset.mk B (Gauge.map f.ambient (t i)) = x.prev i ∧
      Coset.mk B (Gauge.map f.ambient (t i) * (P.step i).diag (D'.z i)) = x.post i) :
    ∃ y : D.Framed, y.string.map f = x ∧ y.close = c ∧ y.tail = t := by
  let g : P.Vertex → Gauge n E R := Fin.cases (D.F c)
    (fun i => t (.inl i) * (P.step (.inl i)).diag (D.z (.inl i)))
  have hg (j) : Coset.mk B (Gauge.map f.ambient (g j)) = x.lat j := by
    cases j using Fin.cases with
    | zero =>
      change Coset.mk _ (Gauge.map _ (D.F c)) = _
      rw [f.F,x.start,← hc]; rfl
    | succ i =>
      change Coset.mk _ (Gauge.map _ (_ * _)) = _
      rw [map_mul,Step.map_diag,f.z]
      exact (ht (.inl i)).2
  let p : (i : P.Panel) → Gauge (P.size i) (P.Factors i) R
    | .inl i => g i.castSucc
    | .inr _ => 1
  have hp (i) : Coset.mk B (Gauge.map f.ambient (p i)) = x.prev i := by
    cases i
    · exact hg _
    · change Coset.mk _ (Gauge.map _ 1) = _; rw [map_one]; rfl
  have he i : Coset.mk A (p i) = Coset.mk A (t i) := hinj ((hp _).trans (ht i).1.symm)
  choose a ha using fun i => Coset.mk_eq_mk.mp (he i)
  have hl : Coset.mk A (g (Fin.last _)) = Coset.mk A c := hinj ((hg _).trans hc.symm)
  obtain ⟨b,hb⟩ := Coset.mk_eq_mk.mp hl
  obtain ⟨y,hd,hc,hg'⟩ := Framed.exists_framed (D := D) (a,b) c g rfl
    (fun i => congrArg (· * _) (ha (.inl i)).symm) hb.symm
  have yp (i) : y.prev i = p i := by
    cases i
    · exact congrFun hg' _
    · rfl
  have yt (i) : y.tail i = t i := by rw [Framed.tail,yp,hd]; exact ha i
  refine ⟨y,String.ext ?_ ?_,hc,funext yt⟩
  · funext j
    change f.coset (y.string.lat j) = _
    rw [Framed.string_lat,hg']
    exact hg _
  · funext i
    change f.coset (y.string.post (.inr i)) = _
    rw [Framed.string_post,Framed.post_eq_tail,yt,coset,Coset.map_mk,
      map_mul,Step.map_diag,f.z]
    exact (ht _).2

end OAI.NumberTheory.Langlands.LatticeModifications.Tags.Hom
