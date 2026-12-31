module

public import OAI.NumberTheory.Langlands.Spigot
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Maps of multipliers

Transport the rotor property along tensor functors or a change of parameter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Spigot
open scoped Ac

theorem split_map {C D : Ac} (F : AF C D)
    {X Y Z : C} {p : Mor X Y} {q : Mor X Z} (h : (bip.lift p q).IsIso) :
    (bip.lift (F.map p) (F.map q)).IsIso := by
  rw [← F.bipIso_lift]
  exact (F.map_isIso h).seq (F.bipIso _ _).hom_isIso

theorem split_seq {C : Ac} {X Y Z W : C} {p : Mor X Y} {q : Mor X Z}
    (h : (bip.lift p q).IsIso) {t : Mor Z W} (ht : t.IsIso) :
    (bip.lift p (q ≫ₐ t)).IsIso := by
  have e : bip.lift p (q ≫ₐ t) = bip.lift p q ≫ₐ bip.map (aid Y) t := by
    apply bip.ext_in <;> simp
  rw [e]
  exact h.seq (bip.iso (.refl Y) ht.iso).hom_isIso

variable {N M : Ac} [Tensor N] [Tensor M] {Y Y' : N}

/-- Image under a tensor functor. -/
@[instance_reducible] def map (F : STFun N M) (v : Spigot Y) : Spigot (F Y) where
  carrier := F v.carrier
  val := F.map v.val ≫ₐ (F.mul ..).inv

theorem Tower.map (F : STFun N M)
    {root top : Spigot Y} {n} {p} (h : Tower root n top p) :
    Tower (root.map F) n (top.map F) (F.map p) := by
  induction h with
  | leaf => rw [F.map_aid]; exact .leaf
  | @fork n c t π p q _ s l r ih =>
    apply Tower.fork ih (split_seq (split_map F.toAF s) (F.mul ..).inv_isIso)
    · apply (F.mul Y root.carrier).hom_isIso.cancel_right.mp
      simp only [Spigot.map, Mor.add_seq, Mor.seq_assoc, F.mul_nat_left]
      rw [← F.braid, raₐ% F.mul_nat_right]
      simp only [IsoA.inv_hom_seq, IsoA.inv_hom, Mor.seq_aid, ← F.map_seq, l, F.map_add]
    · have hl {A B : M} (E : M) (e : IsoA A B) :
          E ◁ₐ e.inv ≫ₐ E ◁ₐ e.hom = aid _ := by rw [← wl_seq, e.inv_hom, tMap_aid]
      have hr {A B : M} (E : M) (e : IsoA A B) :
          e.inv ▷ₐ E ≫ₐ e.hom ▷ₐ E = aid _ := by rw [← wr_seq, e.inv_hom, tMap_aid]
      have cxl : (F Y ◁ₐ (F.mul c.carrier Y).hom ≫ₐ (F.mul ..).hom).IsIso :=
        ((tLeft (F Y)).map_isIso (F.mul ..).hom_isIso).seq (F.mul ..).hom_isIso
      apply cxl.cancel_right.mp
      simp only [Spigot.map, wl_seq, wr_seq, Mor.seq_assoc]
      rw [raₐ% hl, F.mul_nat_left, ← F.assoc, raₐ% hr, raₐ% F.mul_nat_right]
      simp only [IsoA.inv_hom_seq, ← F.map_seq, r]

theorem Hot.map {v : Spigot Y} (h : v.Hot) (F : STFun N M) :
    (v.map F).Hot := by
  obtain ⟨u, rfl, hu⟩ := h
  refine ⟨fun i => (u i).map F, rfl, fun i => ?_⟩
  obtain ⟨p, hp⟩ := hu i
  exact ⟨_, hp.map F⟩

theorem Rotor.map {r : N → ℝ} {r' : M → ℝ} {v : Spigot Y} (h : v.Rotor r)
    (F : STFun N M) (hr : ∀ X, r' (F X) = r X) :
    (v.map F).Rotor r' :=
  ⟨h.hot.map F, (hr _).trans h.rank⟩

/-- Postcompose on the parameter. -/
@[instance_reducible] def post (v : Spigot Y) (e : Mor Y Y') : Spigot Y' where
  carrier := v.carrier
  val := v.val ≫ₐ e ▷ₐ v.carrier

private theorem slide {A A' B B' : N} (f : Mor A A') (g : Mor B B') :
    f ▷ₐ B ≫ₐ A' ◁ₐ g = A ◁ₐ g ≫ₐ f ▷ₐ B' := by rw [wr_seq_wl, wl_seq_wr]

theorem Tower.post {root top : Spigot Y} {n} {p} (h : Tower root n top p)
    {e : Mor Y Y'} (he : e.IsIso) : Tower (root.post e) n (top.post e) p := by
  induction h with
  | leaf => exact .leaf
  | @fork n c t π p q _ s l r ih =>
    have hq : (c.carrier ◁ₐ e).IsIso := (tLeft c.carrier).map_isIso he
    apply Tower.fork ih (split_seq s hq)
    · simp only [Spigot.post, Mor.seq_assoc]
      rw [slide, ← Mor.seq_assoc, l, Mor.add_seq]
      simp only [Mor.seq_assoc]
      rw [← tBraid_nat, raₐ% slide]
    · simp only [Spigot.post, wl_seq, wr_seq, Mor.seq_assoc]
      rw [raₐ% slide, raₐ% r, wr_seq_wl, ← tAssoc_nat,
        ← raₐ% wl_seq_wr (e ▷ₐ _) e, raₐ% slide]

theorem Hot.post {v : Spigot Y} (h : v.Hot) {e : Mor Y Y'} (he : e.IsIso) :
    (v.post e).Hot := by
  obtain ⟨u, rfl, hu⟩ := h
  refine ⟨fun i => (u i).post e, rfl, fun i => ?_⟩
  obtain ⟨p, hp⟩ := hu i
  exact ⟨_, hp.post he⟩

theorem Rotor.post {v : Spigot Y} {r} (h : v.Rotor r) {e : Mor Y Y'} (he : e.IsIso) :
    (v.post e).Rotor r :=
  ⟨h.hot.post he, h.rank⟩

end OAI.NumberTheory.Langlands.Spigot
