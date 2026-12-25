# RESEARCH.md — Cuaderno de Investigación (Problema de Erdős #475, Selección Densa + Rectificación para Palomar)

> **Nota de rigor:** Este documento resume el estado matemático y formal del envío a Palomar Registry para el Problema de Erdős #475, centrado exclusivamente en los **4 teoremas comparados** del régimen denso y de rectificación (`comparator.json` / `Challenge.lean` / `Solution.lean`). Cada comprobación automatizada se reporta con su alcance exacto: el kernel de Lean 4 (`v4.36.0`) verifica la corrección lógica de los teoremas en `Solution.lean` y `LeanVerifier/*` (mientras `Challenge.lean` contiene deliberadamente 4 placeholders `sorry` como archivo de enunciados de Palomar Comparator); `src/verify_citations.py` realiza únicamente una comprobación automática de existencia de identificadores (`identifier lookup`) contra `export.arxiv.org` (título no vacío y URL `/abs/`, sin verificar por sí solo autoría, numeración de teoremas ni afirmaciones matemáticas, revisadas por separado contra los artículos originales); y toda afirmación distingue estrictamente entre demostración formal en el kernel de Lean 4 (`formal_proof`) y evidencia computacional (`numerical_evidence`).

---

## 1. Problema y Enunciado Canónico Exacto

- **Problema:** **Erdős Problem #475** (*Graham's Rearrangement Conjecture*, 1971).
- **Referencias oficiales:** `https://erdosproblems.com/475` · `https://erdosproblemaday.com/` · `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/475.lean`).
- **Enunciado formal intacto en `475.lean` (`leanprover/lean4:v4.36.0`):**

```lean
abbrev IsValidOrdering {p : ℕ} (A : Finset (ZMod p)) (l : List (ZMod p)) : Prop :=
  l.Nodup ∧ l.toFinset = A ∧
    ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
      (l.take m).sum = (l.take n).sum → m = n

@[category research open, AMS 5 11, question]
theorem erdos_475 : ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  sorry
```

### Auditoría Semántica y Casos Borde (Crítico contra *vacuous truth*)
1. `0 ∉ A`: el elemento `0` de $\mathbb{F}_p$ está excluido; por tanto, $|A| \le p - 1$ y el conjunto complementario de residuos no nulos omitidos $B = (\mathbb{F}_p \setminus \{0\}) \setminus A$ tiene cardinal $|B| = (p - 1) - |A|$. En particular, el régimen denso **$|A| = p - 4$** corresponde a un complementario de tamaño **$|B| = 3$**.
2. Las sumas parciales comparadas son **estrictamente no vacías** ($1 \le m \le |A|$). Por tanto, una suma parcial intermedia o la **suma total igual a `0 mod p` SÍ está permitida** (ver `zero_total_sum_example` en `475.lean`: `A = {1, 4}`, `l = [1, 4]` en $\mathbb{F}_5$ da sumas parciales `[1, 0]`, válidas).
3. Casos borde verificados en todas las pruebas: $p = 2$ ($A \in \{\emptyset, \{1\}\}$), $A = \emptyset$ (`l = []`), $|A| \in \{1, 2, 3\}$, subconjuntos de suma cero ($\sum_{a \in A} a = 0$) y aritmética sin resta truncada en `ℕ` (formulando $p \le |A| + 4$ en lugar de $|A| \ge p - 4$ para evitar el truncamiento `p - 4 = 0` en $p \in \{2, 3\}$).

---

## 2. Estado del Arte (Literatura Externa, NO Formalizada Aquí salvo Kravitz)

Los identificadores arXiv siguientes se comprobaron mediante consulta de identificadores (`identifier lookup`) en `export.arxiv.org` (`src/verify_citations.py`), y sus títulos, autores y numeración de teoremas se contrastaron directamente contra los artículos de arXiv:

1. **Régimen asintótico (primos / conjuntos suficientemente grandes — constante NO efectiva):**
   - **Huy Tuan Pham & Lisa Sauermann (feb. 2026)**, *On Graham's rearrangement conjecture*, `arXiv:2602.15797`: prueba la conjetura para $|S| \le p^{1-\alpha}$ con $|S|$ suficientemente grande respecto a $\alpha$, resolviendo la conjetura de Graham para **todos los primos suficientemente grandes $p \ge p_0$**.
   - **Peiru Kuang & Yan Wang (oct. 2026)**, *Graham's rearrangement conjecture in finite abelian groups*, `arXiv:2610.34424`: demuestra la existencia de un umbral absoluto $n_0$ tal que todo $S \subseteq G \setminus \{0\}$ en un grupo abeliano finito con $|S| \ge n_0$ admite un ordenamiento válido.
   - **Hoi H. Nguyen, Tuan Tran & Van H. Vu (oct. 2026)**, *Anti-concentration and Graham's rearrangement problem in finite abelian groups*, `arXiv:2610.40712`: resuelve el régimen grande vía método probabilístico, absorción y momentos de Fourier.
   - **Peiru Kuang & Yan Wang (dic. 2026)**, *Graham's rearrangement conjecture in finite groups*, `arXiv:2612.02209`: estudia extensiones del problema en grupos finitos generales.
2. **Régimen de rectificación y conjuntos pequeños:**
   - **Noah Kravitz (2024)**, *Rearranging small sets for distinct partial sums*, `arXiv:2407.01835`: prueba el caso entero $\mathbb{Z} \setminus \{0\}$ (**Theorem 1.3**, mediante ordenamiento positivo-antes-que-negativo) y el régimen $|A| \le \log p / \log \log p$ en $\mathbb{F}_p \setminus \{0\}$ (**Theorem 1.2**, mediante el teorema de rectificación por isomorfismo de Freiman de Lev, **Theorem 2.1**). Formalizado/adaptado aquí en `LeanVerifier/Erdos475Rectification.lean` (`Erdos475.erdos_475_int` y `Erdos475.erdos_475_card_pow_lt`).
   - **Benjamin Bedert & Noah Kravitz (2024)**, *Graham's rearrangement conjecture beyond the rectification barrier*, `arXiv:2409.07403`: mejora a $|A| \le \exp((\log p)^{1/4})$ mediante conjuntos disociados.
   - **Simone Costa & Marco Antonio Pellegrini (2020)**, *Some new results about a conjecture by Brian Alspach*, `arXiv:2003.05939` ($|A| \le 12$) y **Simone Costa, Stefano Della Fiore, Mattia Fontana & Lluís Vena (mar. 2026)**, *Graham conjecture on small sets in abelian groups*, `arXiv:2603.20961` ($|A| \le 20$ en grupos abelianos finitos, $|A| \le 22$ con suma cero; no formalizado aquí, citado únicamente para la brecha combinada con la literatura).
3. **Régimen denso ($|A| = p - k$ para todo primo $p$):**
   - **Jacob Hicks, M. A. Ollis & John R. Schmitt (2019)**, *Distinct Partial Sums in Cyclic Groups: Polynomial Method and Constructive Approaches*, `arXiv:1809.02684`: resuelve el régimen denso de la conjetura de Alspach para subconjuntos de suma no nula de orden primo con $|A| \ge p - 3$ (incluyendo $|A| = p - 1$ de Graham 1971 y $|A| = p - 2$).
   - **Frontera densa incondicional formalizada en este trabajo:** **$|A| \ge p - 4$** (i.e., $p \le |A| + 4$, cubriendo **tanto** conjuntos de suma nula como de suma no nula, para **todos los primos $p$**), demostrada de forma cerrada, constructiva y sin búsqueda en Lean 4 (`Erdos475.erdos_475_dense_ge_sub_four`), más la sub-frontera incondicional en $|A| = p - 5$ cuando $\sum A \neq 0 \land -\sum A \notin A$ (`Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`). *(Nota: un envío informal concurrente sin formalización en Lean 4 por Josep Tormo Costa en `erdosproblemaday.com/submission/hx29xm`, 21–22 dic. 2026, cubre también $|A| = p - 4$ y $|A| = p - 5$.)*
4. **Formalizaciones relacionadas:**
   - `google-deepmind/formal-conjectures` (`475.lean`): contiene `card_le_three` ($|A| \le 3$) y `primes_below_eight` ($p < 8$).
   - `palomar-registry.org` (`PALOMAR-2026-10-02-000001`): formalización independiente y complementaria del régimen asintótico intermedio de Pham–Sauermann ($C_\alpha \le |S| \le p^{1-\alpha}$, `arXiv:2602.15797v1`).

---

## 3. Los Cuatro Teoremas Comparados Verificados en el Kernel de Lean 4 (`v4.36.0`)

Todos los teoremas expuestos en `comparator.json` / `Challenge.lean` / `Solution.lean` usan la definición **exacta carácter a carácter** de `IsValidOrdering` de `FormalConjectures/ErdosProblems/475.lean` (expresada en línea en `Challenge.lean` únicamente con primitivas de Mathlib). En **`Solution.lean` y todos los módulos de demostración bajo `LeanVerifier/`**, compilan con `lake build` sin `sorryAx`, sin `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler` ausentes), sin tablas de máscaras finitas en el grafo de importaciones de `Solution.lean`, y dependiendo únicamente de los axiomas estándar `[propext, Classical.choice, Quot.sound]`. **`Challenge.lean`** contiene deliberadamente **4 placeholders `sorry`** correspondientes a los 4 teoremas comparados.

### 3.1. Formalización y Adaptación de la Rectificación de Kravitz (`LeanVerifier/Erdos475Rectification.lean`)
- **Teorema 1 (`Erdos475.erdos_475_int`, Kravitz `arXiv:2407.01835`, Theorem 1.3):**
  $$\forall A \subseteq \mathbb{Z} \setminus \{0\} \text{ finito},\quad \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
  Demostrado a partir de `erdos_475_int_bounded`, que formaliza la prueba inductiva positivo-antes-que-negativo de Kravitz con todas las sumas parciales acotadas en $[-\sum N, +\sum P]$.
- **Teorema 2 (`Erdos475.erdos_475_card_pow_lt`, rectificación explícita en $\mathbb{F}_p$):**
  $$\forall p \text{ primo},\; \forall A \subseteq \mathbb{F}_p \setminus \{0\},\quad |A|^{|A|} < p \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
  Combina `erdos_475_int_bounded` con una dilatación autocontenida por el principio del palomar de Dirichlet directamente sobre `ZMod p` (en lugar del criterio de isomorfismo de Freiman de Lev, Theorem 2.1, usado por Kravitz en su prueba del Theorem 1.2). Para todo primo $p \ge 7$, la condición logarítmica $|A| \le \log p / \log \log p$ implica $|A|^{|A|} < p$, y la condición de potencia cubre casos adicionales (por ejemplo, $p = 29, |A| = 3$, donde $3^3 = 27 < 29$ mientras $\log 29 / \log \log 29 \approx 2.77$).

### 3.2. Construcción Densa Incondicional para Todo Primo $p$: $|A| \ge p - 4$ (`LeanVerifier/Erdos475Walecki.lean` + `LeanVerifier/Erdos475Dense4.lean`)
- **Teorema 3 (`Erdos475.erdos_475_dense_ge_sub_four`):**
  $$\forall p \text{ primo},\; \forall A \subseteq \mathbb{F}_p \setminus \{0\},\quad p \le |A| + 4 \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
- **Construcción de forma cerrada (cero búsqueda, cero casos finitos por fuerza bruta):**
  1. **Terraza de Walecki–FGM (`Erdos475Walecki.lean`):** Para todo primo impar $p = 2m + 1$, la sucesión de diferencias $z_j = v_{j+1} - v_j \pmod p$ de la terraza de Walecki (`waleckiDiffList p`) recorre $\mathbb{F}_p^\times$ con todas sus sumas parciales no vacías distintas (cubre $|A| = p - 1$, $p - 2$, y $p - 3$, incluyendo el caso de suma cero $B = \{b, -b\}$ mediante la construcción explícita `L_big ++ [b * m]`).
  2. **Lema de Razón Buena en $B = \{b_1, b_2, b_3\}$ (`three_subset_has_good_ratio`):** Para todo primo $p \ge 11$ y todo subconjunto $B$ de tamaño 3 en $\mathbb{F}_p^\times$, existe un par $\{u, v\} \subset B$ cuya razón $v/u \notin \{-1, -3, -3^{-1}\}$. Si todos los pares cayeran en ese conjunto prohibido, la normalización por $b_1^{-1}$ forzaría $p \mid 2, 4, 6, 10 \text{ o } 28$, imposible para $p \ge 11$.
  3. **Colocación Adyacente Explícita (`good_ratio_first_half_adj`):** Toda razón $\rho \notin \{0, 1, -1, -3, -3^{-1}\}$ determina explícitamente $d = ((\rho + 1)^{-1}).\mathrm{val} \in [2, m - 1]$ (o su simétrico tras intercambiar $u \leftrightarrow v$), de modo que $i = m - 1 - d \in [0, m - 3]$ y la dilatación $c = u z_i^{-1}$ sitúan $\{u, v\}$ en las posiciones adyacentes $(i, i+1)$ con $z_i + z_{i+1} = (-1)^i$ y el tercer elemento $w$ en alguna posición $k \notin \{i, i+1\}$.
  4. **Lema Unificado de Empalme de 2 Arcos y Reflexión de Paridad (`waleckiVert_splice_disjoint`):** Al rotar la terraza de Walecki a $i$ y concatenar los dos arcos restantes $L_2 \mathbin{++} L_1$ (omitiendo $\{z_i, z_{i+1}, z_k\}$), las sumas parciales cruzadas son completamente disjuntas siempre que $i \equiv k \pmod 2$ o $k = m - 1$. Si $(i, k)$ no satisface este predicado, la dilatación por $-1$ transforma $(i, k)$ en $(2m - 3 - i, k')$ (con $k' = m - 1$ si $k = 2m - 1$, y $2m - 2 - k$ en caso contrario), que **siempre** satisface la condición de paridad.
  5. Para $p < 11$ ($p \in \{2, 3, 5, 7\}$), $p \le |A| + 4$ con $|A| = p - 4$ implica $|A| \le 3$, cubierto directamente por `erdos_475_card_le_three`.

### 3.3. Sub-Frontera Densa en $|A| = p - 5$ vía Absorción del Complementario de Suma (`LeanVerifier/Erdos475Extended.lean`)
- **Teorema 4 (`Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`):**
  $$\forall p \text{ primo},\; \forall A \subseteq \mathbb{F}_p \setminus \{0\},\quad p \le |A| + 5 \land \bigl(p \le |A| + 4 \lor (\sum_{a \in A} a \neq 0 \land -\sum_{a \in A} a \notin A)\bigr) \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
  Si $S = \sum_{a \in A} a \neq 0$ y $-S \notin A$, entonces $A' = A \cup \{-S\} \subseteq \mathbb{F}_p \setminus \{0\}$ tiene tamaño $|A| + 1 \ge p - 4$ y suma total $0$. Aplicando `erdos_475_dense_ge_sub_four` a $A'$, rotando $-S$ al final y recortándolo (`erdos_475_of_neg_sum_not_mem`) se obtiene un ordenamiento válido de $A$. Para primos impares $p \ge 5$ en el borde $|A| = p - 5$ ($|B| = 4$), la condición $-\sum A \notin A \cup \{0\}$ equivale a que 3 de los 4 residuos no nulos omitidos sumen $0 \bmod p$.

### 3.4. Cobertura Exacta de los 4 Teoremas Comparados
- **Cubierto directamente:** todo $A \subseteq \mathbb{Z} \setminus \{0\}$ finito, y para todo primo $p$ todo $A \subseteq \mathbb{F}_p \setminus \{0\}$ con $|A|^{|A|} < p$, $p \le |A| + 4$, o $p \le |A| + 5 \land \sum A \neq 0 \land -\sum A \notin A$ (en particular, 100 % de los subconjuntos para $p \in \{2, 3, 5, 7\}$).
- **NO cubierto por estos 4 teoremas por sí solos:** para todo primo $p \ge 11$, los subconjuntos $A \subseteq \mathbb{F}_p \setminus \{0\}$ con $|A|^{|A|} \ge p$ y $|A| \le p - 5$ tales que (si $|A| = p - 5$) $\sum A = 0 \lor -\sum A \in A$ — comenzando en $p = 11$ con $|A| = 3$ (en concreto $3 \le |A| \le 5$ y los casos excluidos de $|A| = 6$ en $p = 11$).
- **Módulos auxiliares no comparados:** `Erdos475SmallPrimes.lean`, `Erdos475Cert.lean`, `Erdos475Main.lean` y los lemas auxiliares de conjuntos pequeños de `Erdos475Extended.lean` permanecen en `LeanVerifier/` por continuidad del repositorio, pero **no** forman parte de `comparator.json` / `Challenge.lean` / `Solution.lean` ni de los resultados reclamados en este envío a Palomar.

---

## 4. Separación Estricta: Prueba Formal (Comparada) vs. Evidencia Numérica

| Tipo | Estado | Descripción exacta | Artefacto verificable |
| :--- | :---: | :--- | :--- |
| **Teorema Comparado (`formal_proof`)** | **VERIFICADO (Lean 4)** | Todo $A \subseteq \mathbb{Z} \setminus \{0\}$ finito admite un ordenamiento válido (Kravitz `arXiv:2407.01835`, Theorem 1.3). | `Solution.lean` (`Erdos475.erdos_475_int`), `LeanVerifier/Erdos475Rectification.lean` |
| **Teorema Comparado (`formal_proof`)** | **VERIFICADO (Lean 4)** | Todo primo $p$ y todo $A \subseteq \mathbb{F}_p^\times$ con $|A|^{|A|} < p$ (rectificación explícita por palomar de Dirichlet + `erdos_475_int_bounded`). | `Solution.lean` (`Erdos475.erdos_475_card_pow_lt`), `LeanVerifier/Erdos475Rectification.lean` |
| **Teorema Comparado (`formal_proof`)** | **VERIFICADO (Lean 4)** | Todo primo $p$ y todo $A \subseteq \mathbb{F}_p^\times$ con $p \le |A| + 4$ (i.e. $|A| \in \{p-4, p-3, p-2, p-1\}$, incluyendo suma cero). | `Solution.lean` (`Erdos475.erdos_475_dense_ge_sub_four`), `LeanVerifier/Erdos475Dense4.lean`, `LeanVerifier/Erdos475Walecki.lean` |
| **Teorema Comparado (`formal_proof`)** | **VERIFICADO (Lean 4)** | Todo primo $p$ y todo $A \subseteq \mathbb{F}_p^\times$ con $p \le |A| + 5$ y ($p \le |A| + 4 \lor (\sum A \neq 0 \land -\sum A \notin A)$). | `Solution.lean` (`Erdos475.erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`), `LeanVerifier/Erdos475Extended.lean` |
| **Evidencia Numérica (`numerical_evidence`)** | **COMPROBADO (Python, no formal)** | Construcción cerrada $p - 4$: 0 fallos en 110.100 ternas $(p, i, k)$ ($11 \le p \le 151$), 5.710 órbitas densas ($2 \le p \le 73$) y 200 muestras aleatorias hasta $p = 9973$. | `experiments/p475_fp_orderings/dense_complement_results.json` |
| **Evidencia Numérica (`numerical_evidence`)** | **COMPROBADO (Python, no formal)** | Absorción de suma nula (0 fallos en 999 órbitas elegibles, $11 \le p \le 43$) y obstrucción exacta de cirugía de 4 arcos en terrazas Walecki+Gordon para $|B|=4$ ($p=29$: 5/735 fallos Walecki, 4/735 conjuntos; $p=31$: 15/917 Walecki, 13/917 conjuntos; todos con testigo válido fuera de cirugía de 4 arcos). | `experiments/p475_fp_orderings/p5_terrace_and_small_sets_results.json` |
| **Evidencia Numérica (`numerical_evidence`)** | **COMPROBADO (Python, no formal)** | Búsqueda adversarial acotada en 493 instancias extremales ($47 \le p \le 199$): 481 resueltas, 12 fuera del presupuesto heurístico, **0 contraejemplos verificados**. | `experiments/p475_fp_orderings/adversarial_extremal_results.json` |

---

## 5. Bloqueo Estructural Real y Brecha Combinada con la Literatura

Distinguimos explícitamente la cobertura del código Lean aquí formalizado (Sección 3.4) de la brecha más estrecha que resulta al combinar nuestro teorema denso con teoremas **externos reportados en la literatura (NO formalizados en este repositorio)**:

1. **Constantes no efectivas en el régimen asintótico (literatura externa):** Los teoremas de Pham–Sauermann (`arXiv:2602.15797`), Kuang–Wang (`arXiv:2610.34424`) y Nguyen–Tran–Vu (`arXiv:2610.40712`) emplean argumentos probabilísticos de absorción y anti-concentración de Fourier con umbrales $p_0, n_0$ no explicitados, fuera del alcance de una verificación finita de los primos $p < p_0$.
2. **Brecha intermedia combinada con la literatura ($21 \le |A| \le p - 5$ para $29 \le p < p_0$):** Combinando el teorema denso aquí formalizado ($|A| \ge p - 4$) con el límite externo de conjuntos pequeños ($|A| \le 20$ de Costa–Della Fiore–Fontana–Vena `arXiv:2603.20961`) y el resultado asintótico externo ($p \ge p_0$ de Pham–Sauermann `arXiv:2602.15797`), la banda abierta restante en la literatura se estrecha a $21 \le |A| \le p - 5$ para primos intermedios $29 \le p < p_0$ (con el sub-caso $|A| = p - 5$, $\sum A \neq 0 \land -\sum A \notin A$ también cubierto por `erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`). Ninguno de esos resultados externos está formalizado en este repositorio.
3. **Obstáculo técnico cuantificado hacia $|A| = p - 5$ ($|B| = 4$) general:** Nuestra auditoría exhaustiva por órbitas en `p5_terrace_and_small_sets.py` muestra que la **cirugía completa de 4 arcos sobre la terraza de Walecki–FGM** (probando las $p - 1$ dilataciones $\times 4!$ permutaciones $\times 2^4$ inversiones de arcos) **falla a partir de $p = 29$** (`5 / 735` órbitas fallidas en $p = 29$; `15 / 917` en $p = 31$), y que **4 órbitas en $p = 29$** (`(1, 2, 22, 25)`, `(1, 3, 20, 23)`, `(1, 4, 6, 14)`, `(1, 4, 13, 17)`) y **13 órbitas en $p = 31$** resisten **simultáneamente** todas las cirugías de 4 arcos sobre Walecki–FGM y sobre todas las terrazas geométricas de Gordon $[1, g, g^2, \dots, g^{p-2}]$ (aunque todas admiten ordenamientos válidos no provenientes de cortes en 4 arcos).

---

## 6. Estado de Publicación, Auditoría y Enlaces

- **Paquete Palomar (selección densa + rectificación):** Archivos raíz `Challenge.lean` (4 placeholders `sorry` deliberados como archivo de enunciados Comparator), `Solution.lean` (0 `sorry`, 0 `native_decide`, solo `[propext, Quot.sound, Classical.choice]`), `comparator.json`, `formalization.yaml` (formato `source-based`, versión `v0.4`), `LeanVerifier/Erdos475*.lean` (0 `sorry`, 0 `native_decide`, 0 axiomas personalizados), `README.md` y `AI_DISCLOSURE.md` (conforme a Leiden Declaration 2026).
- **Revisión previa de Palomar:** El commit anterior (`ba83f1f`) superó la verificación mecánica y de renderizado de Palomar (`51596736309`), y su revisión editorial automatizada solicitó restringir la selección de Comparator a los resultados densos y de rectificación (retirando los resultados de conjuntos pequeños y primos pequeños). Esta revisión implementa exactamente dicho recorte.
- **Repositorio Público en GitHub:** `https://github.com/jose-ponce-1/erdos-problem-475` (rama `main`).
