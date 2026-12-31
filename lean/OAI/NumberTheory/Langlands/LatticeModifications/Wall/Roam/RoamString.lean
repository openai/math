module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam.RoamSquare
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Sides

/-!
# Switching tuners across a flip (affinoid locally)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam

open Exchange

variable {G : Ground} {F : FieldOver G} {A : House F.K}
  {n : ℕ} {E I : Type} {x y : Step n E}
  {γ α : Tag G.p F.K} {Q Q' : Osc F}

abbrev tag (Q : Osc F) (γ : Tag G.p F.K) := γ.map _ Q.incl.depthBound

lemma extend_alpha (f : Q.Hom Q') (γ) :
    f.w (tag Q γ).α = (tag Q' γ).α :=
  congrArg (fun i => i.w γ.α) f.comp_incl

lemma extend_z (f : Q.Hom Q') (γ) :
    Units.map f.frame.toMonoidHom (tag Q γ).z = (tag Q' γ).z := by
  apply Units.ext
  change f.frame (algebraMap _ _ _) = _
  rw [f.frame_algebraMap, extend_alpha]
  rfl

local notation "ι" => algebraMap _ _

-- Algebra as in Exchange.Actual.
lemma diagonal {d : Square n E Q.W} (h : d.Valid x y (tag Q γ).α (tag Q α).α)
    (r : Gauge n E Q.Frame) :
    ∃ L, y.Modifies (tag Q α).z (Coset.mk Q.W r) L ∧
      x.Modifies (tag Q γ).z L
        (Coset.mk Q.W (r * x.diag (tag Q γ).z * Gauge.map ι d.g * y.diag (tag Q α).z)) := by
  have e : x.diag (tag Q γ).z * Gauge.map ι d.g * y.diag (tag Q α).z =
      Gauge.map ι d.a * y.diag (tag Q α).z * Gauge.map ι d.b * x.diag (tag Q γ).z *
      Gauge.map ι d.c := (Square.valid_unit_iff (d := d.map ι)).mp (h.map ι)
  refine ⟨_, (Step.modifies_mk ..).mpr ⟨d.a, rfl⟩, (Step.modifies_mk ..).mpr ⟨d.b, ?_⟩⟩
  rw [mul_assoc (r * x.diag _), mul_assoc r (x.diag _), ← mul_assoc (x.diag _), e]
  simp only [← mul_assoc]
  exact (Coset.mk_mul_map _ _).symm

abbrev push (f : Q.Hom Q') :=
  Coset.map (n := n) (E := E) _ _ f.frame_algebraMap

local notation "B" => F.perf A

lemma cross (sol : LocalSolve) (h : Cloven F γ α) (hx : x.rank = 1) (hy : y.rank = 1)
    {X Y Z : Coset n E (B).W (B).Frame} (u : x.Modifies (tag B γ).z X Y)
    (v : y.Modifies (tag B α).z Y Z) :
    Around A fun d => ∃ L,
      y.Modifies (tag _ α).z (push d.osc X) L ∧ x.Modifies (tag _ γ).z L (push d.osc Z) := by
  obtain ⟨r,rfl,rfl⟩ := u
  obtain ⟨g,rfl⟩ := (Step.modifies_mk ..).mp v
  refine (square sol h hx hy g).mono ?_
  rintro d ⟨b,e,j⟩
  have m : Gauge.map d.osc.frame (Gauge.map ι g) = Gauge.map ι (Gauge.map d.osc.w g) :=
    Coset.shiftMap_map (Equiv.refl _) _ _ d.osc.frame_algebraMap _
  rw [push,Coset.map_mk,Coset.map_mk,map_mul,map_mul,map_mul,x.map_diag,y.map_diag,
      extend_z,extend_z,m,← e]
  exact diagonal j _

section
variable (F) (S : Sides n E I) (f : S.Panel → Tag G.p F.K)

def Turn (s t : Bool) : Prop :=
  Plain (S.arr s) (S.arr t) ∨
  ∃ i j, Flip (S.arr s) (S.arr t) i j ∧ Cloven F (f (.inl i)) (f (.inl j))

abbrev rail (Q : Osc F) (s) :=
  Tags.ofTag (S.arr s).profile S.perm (fun k => tag Q (f ((S.arr s).panelEquiv k)))

variable {F S f} {s t : Bool}

def Aligned (u : (rail F S f Q s).String) (v : (rail F S f Q t).String) : Prop :=
  (∀ k, u.aux k = v.aux k) ∧ (∀ i j, Meets (S.arr s) (S.arr t) i j → u.lat i = v.lat j)

abbrev run (m : Q.Hom Q') :
    Tags.Hom (rail F S f Q s) (rail F S f Q' s) :=
  Tags.wittHom _ m.depthBound (fun _ => extend_alpha m _)

lemma Aligned.map {u : (rail F S f Q s).String} {v : (rail F S f Q t).String}
    (h : Aligned u v) (m : Q.Hom Q') :
    Aligned (u.map (run m)) (v.map (run m)) :=
  ⟨fun k => congrArg (Coset.map _ _ m.frame_algebraMap) (h.1 k),
   fun i j a => congrArg (push m) (h.2 i j a)⟩

-- Next lemmas follow Exchange.Sides verbatim (with ring coefficients).
lemma travel_iff (i : I) (X Y : Coset n E Q.W Q.Frame) :
    ((S.arr s).profile.step (.inl (pos (S.arr s) i))).Modifies
      ((rail F S f Q s).z (.inl (pos (S.arr s) i))) X Y ↔
    (S.step i).Modifies (tag Q (f (.inl i))).z X Y := by
  change ((S.arr s).profile.word.get (pos (S.arr s) i)).Modifies
    (tag Q (f (.inl ((S.arr s).legEquiv (pos (S.arr s) i))))).z X Y ↔ _
  rw [Arrangement.word_get, pos, Equiv.apply_symm_apply]

lemma travel (x : (rail F S f Q s).String) (i : I) :
    (S.step i).Modifies (tag Q (f (.inl i))).z (x.lat (src (S.arr s) i)) (x.lat (dst (S.arr s) i)) :=
  (travel_iff (s := s) ..).mp (x.leg (pos (S.arr s) i))

lemma deliver (x : (rail F S f Q s).String) (L : (S.arr t).profile.Vertex → Coset n E Q.W Q.Frame)
    (hL : ∀ u v, Meets (S.arr s) (S.arr t) u v → x.lat u = L v)
    (hleg : ∀ k, (S.step k).Modifies (tag Q (f (.inl k))).z (L (src (S.arr t) k)) (L (dst (S.arr t) k))) :
    ∃ y : (rail F S f Q t).String, Aligned x y := by
  refine ⟨⟨L, x.aux, ?_, ?_, x.auxMod⟩, fun _ => rfl, hL⟩
  · rw [← hL _ _ meets_zero, ← hL _ _ meets_last]
    exact x.start
  · intro m
    obtain ⟨k, rfl⟩ := (S.arr t).legEquiv.symm.surjective m
    exact (travel_iff ..).mpr (hleg k)

lemma swap_plain (x : (rail F S f Q s).String) (e : Plain (S.arr s) (S.arr t)) :
    ∃ y : (rail F S f Q t).String, Aligned x y := by
  let L := x.lat ∘ (peer (S.arr t) (S.arr s))
  have hL : ∀ u v, Meets (S.arr s) (S.arr t) u v → x.lat u = L v :=
    fun _ _ w => congrArg x.lat (Fin.ext w.val)
  apply deliver x L hL
  intro k
  rw [← hL _ _ (e.inbound k), ← hL _ _ (e.outbound k)]
  exact travel x k

lemma swap (sol : LocalSolve) (h : Turn F S f s t) (x₀ : (rail F S f B s).String) :
    Around A fun d => ∃ y : (rail F S f (F.perf d.obj) t).String,
      Aligned (x₀.map (run d.osc)) y := by
  rcases h with e | ⟨i,j,e,g⟩
  · exact Around.single (swap_plain _ e)
  have fwd := travel x₀ i
  rw [e.middle] at fwd
  refine (cross sol g (S.rank_one i) (S.rank_one j) fwd (travel x₀ j)).mono ?_
  rintro d ⟨Z,hZ,hZ'⟩
  let x := x₀.map (run d.osc)
  let L := Function.update (x.lat ∘ peer (S.arr t) (S.arr s)) (dst (S.arr t) j) Z
  have hL : ∀ u v, Meets (S.arr s) (S.arr t) u v → x.lat u = L v := by
    intro u v w
    unfold L
    rw [Function.update_of_ne (e.symm.meets.mp w.symm).2]
    exact congrArg x.lat (Fin.ext w.val)
  have hmid : L (dst (S.arr t) j) = Z := Function.update_self ..
  apply deliver x L hL
  intro k
  by_cases hi : k = i
  · rw [hi, ← e.symm.middle, hmid, ← hL _ _ e.last]
    exact hZ'
  by_cases hj : k = j
  · rw [hj, hmid, ← hL _ _ e.first]
    exact hZ
  rw [← hL _ _ (e.inbound hi hj), ← hL _ _ (e.outbound hi hj)]
  exact travel x k

lemma Aligned.frames {u : (rail F S f Q s).Framed} {v : (rail F S f Q t).Framed}
    (h : Aligned u.string v.string) (m : Q.Hom Q') :
    Aligned (u.map (run m)).string (v.map (run m)).string := by
  rw [Tags.Framed.map_string, Tags.Framed.map_string]
  exact h.map _

lemma run_comp {Q''} (a : Q'.Hom Q'') (b : Q.Hom Q') :
    run (S := S) (f := f) (s := s) (a.comp b) = (run a).comp (run b) := by
  exact Tags.Hom.ext (b.w_comp a) (b.frame_comp a)

end

variable {M : Type} (S : M → Sides n E I)
  (f : (i : M) → (S i).Panel → Tag G.p F.K) (s t : M → Bool)
  (u : (i : M) → (rail F (S i) (f i) (F.perf A) (s i)).Framed)

lemma switch [Finite M] (sol : LocalSolve)
    (h : ∀ i, Turn F (S i) (f i) (s i) (t i)) :
    Around A fun d => ∀ i, ∃ v : (rail F (S i) (f i) (F.perf d.obj) (t i)).Framed,
      Aligned ((u i).map (run d.osc)).string v.string := by
  let p (d : Door A) (i : M) := ∃ v : (rail F (S i) (f i) (F.perf d.obj) (t i)).Framed,
      Aligned ((u i).map (run d.osc)).string v.string
  cases nonempty_fintype M
  suffices ∀ l : Finset M, Around A (fun d => ∀ i ∈ l, p d i) from
    (this .univ).mono fun _ m i => m i (Finset.mem_univ _)
  intro l
  induction l using Finset.cons_induction with
  | empty => exact Around.single (by simp)
  | cons i l _ ih =>
    refine ih.bind fun d m =>
      (swap sol (h i) ((u i).map (run d.osc)).string).mono ?_
    rintro e ⟨w,k⟩ j hj
    unfold p
    change ∃ v : (rail F (S j) (f j) (F.perf e.obj) (t j)).Framed,
      Aligned ((u j).map (run (Q' := F.perf e.obj) (d.more e).osc)).string v.string
    erw [Door.more_osc, run_comp, Tags.Framed.map_comp]
    rcases Finset.mem_cons.mp hj with (rfl|a)
    · obtain ⟨v,rfl⟩ := Tags.Framed.string_surjective w
      exact ⟨v, by rw [Tags.Framed.map_string]; exact k⟩
    · obtain ⟨v,n⟩ := m j a
      exact ⟨_,n.frames _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam
