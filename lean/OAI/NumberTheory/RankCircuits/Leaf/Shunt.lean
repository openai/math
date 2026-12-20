module

public import OAI.NumberTheory.RankCircuits.Leaf.Sample

/-! Independence as ability to reroute one of two observations
to a fresh slot by permuting the source. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf

variable {A B P Q : Type*} [Finite P] [Nonempty P] [Finite Q] [Nonempty Q]

theorem perm_of_law {X Y : P → A} (h : law X = law Y) :
    ∃ e : Equiv.Perm P, ∀ p, X (e p) = Y p := by
  have c a : Nat.card {p // Y p = a} = Nat.card {p // X p = a} := by
    have d : (law Y).mass a = (law X).mass a := by rw [h]
    rwa [mass_law_card,mass_law_card,div_left_inj' (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      Nat.cast_inj] at d

  let e a := (Finite.card_eq.mp (c a)).some
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem Indep.descend {X : P → A} {Y : P → B} {S : Q → P}
    (h : Indep (fun q => X (S q)) (fun q => Y (S q))) (hs : Uniform S) :
    Indep X Y := by
  rwa [Indep, hs.map (fun p => (X p,Y p)),hs.map,hs.map] at h

theorem Indep.shunt {X : P → A} {Y : P → B} (h : Indep X Y) :
    ∃ e : Equiv.Perm (P × P), (∀ p, X (e p).1 = X p.1) ∧ ∀ p, Y (e p).1 = Y p.2 := by
  have k : law (fun p : P × P => (X p.1, Y p.1)) =
      law (fun p : P × P => (X p.1, Y p.2)) := by
    rw [Uniform.fst.map (fun p => (X p,Y p))]
    exact h.trans (by rw [law,law,law,← prod_unif]; rfl)
  obtain ⟨e,he⟩ := perm_of_law k
  exact ⟨e,fun p => (Prod.mk.inj (he p)).1,fun p => (Prod.mk.inj (he p)).2⟩

theorem Indep.of_shunt {X : P → A} {Y : P → B} (e : Equiv.Perm (P × P))
    (hx : ∀ p, X (e p).1 = X p.1) (hy : ∀ p, Y (e p).1 = Y p.2) :
    Indep X Y := by
  refine Indep.descend ?_ ((Uniform.equiv e).comp Uniform.fst)
  simp_rw [hx, hy]
  exact Indep.fst_snd.of ((Factors.refl _).comp _) ((Factors.refl _).comp _)


theorem Indep.iid {X : P → A} {Y : P → B} (h : Indep X Y) (I : Type*) [Finite I] :
    Indep (fun p : I → P => fun i => X (p i)) (fun p i => Y (p i)) := by
  obtain ⟨e,x,y⟩ := h.shunt
  let f := Equiv.arrowProdEquivProdArrow I (fun _ => P) (fun _ => P)
  apply Indep.of_shunt (f.symm.trans ((Equiv.arrowCongr (Equiv.refl _) e).trans f))
  · intro p; funext i; exact x (p.1 i,p.2 i)
  · intro p; funext i; exact y (p.1 i,p.2 i)

theorem Indep.box {C D : Type*} {X : P → A} {Y : P → B} {Z : Q → C} {W : Q → D}
    (h : Indep X Y) (k : Indep Z W) :
    Indep (fun p : P × Q => (X p.1,Z p.2)) (fun p => (Y p.1,W p.2)) := by
  obtain ⟨e,x,y⟩ := h.shunt
  obtain ⟨f,z,w⟩ := k.shunt
  let g := Equiv.prodProdProdComm P Q P Q
  apply Indep.of_shunt (g.trans ((e.prodCongr f).trans g.symm))
  · exact fun p => Prod.ext (x (g p).1) (z (g p).2)
  · exact fun p => Prod.ext (y (g p).1) (w (g p).2)

theorem Indep.const_left (a : A) (Y : P → B) : Indep (fun _ => a) Y :=
  .of_shunt (Equiv.prodComm _ _) (fun _ => rfl) (fun _ => rfl)


theorem Indep.reveal {X : P → A} {Y : P → B} (h : Indep X Y) :
    Indep (fun p : P × Q => X p.1) (fun p => (Y p.1,p.2)) :=
  (h.box (Indep.const_left () id)).of
    (fun _ _ e => (Prod.mk.inj e).1) (Factors.refl _)

theorem Mutual.iid {I : Type*} {T : I → Type*} {X : ∀ i, P → T i}
    (h : Mutual X) (J : Type*) [Finite J] :
    Mutual (fun i (p : J → P) j => X i (p j)) :=
  fun s => ((h s).iid J).of
    (fun _ _ e => funext fun i => funext fun j => congrFun (congrFun e j) i)
    (fun _ _ e => funext fun i => funext fun j => congrFun (congrFun e j) i)

end OAI.NumberTheory.RankCircuits.Leaf
